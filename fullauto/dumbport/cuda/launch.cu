#include <cuda_runtime.h>
#include "host.cpp"

namespace {
template <typename T> struct Device {
    T *data = nullptr;
    ~Device() {
        if (data) cudaFree(data);
    }
    cudaError_t allocate(size_t n) { return n ? cudaMalloc(&data, n * sizeof(T)) : cudaSuccess; }
    cudaError_t copy(const T *src, size_t n) {
        auto err = allocate(n);
        if (err != cudaSuccess || !n) return err;
        return cudaMemcpy(data, src, n * sizeof(T), cudaMemcpyHostToDevice);
    }
};

__global__ void check_batch(View view, Config cfg, U *arena, U start, U count, Report *out) {
    U i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < count)
        out[start + i] = culean::check(view, cfg, arena + size_t(i) * cfg.scratch, start + i);
}
}

static const char *gpu(const View &src, const Config &cfg, Report *out) {
#define CUDA(call)                                                                                     \
    do {                                                                                               \
        cudaError_t err = (call);                                                                      \
        if (err != cudaSuccess) return cudaGetErrorString(err);                                        \
    } while (0)
    CUDA(cudaDeviceSetLimit(cudaLimitStackSize, cfg.stack));
    size_t actual = 0;
    CUDA(cudaDeviceGetLimit(&actual, cudaLimitStackSize));
    if (actual < cfg.stack) return "CUDA stack limit below requested size";
    Device<Node> nodes;
    Device<Decl> decls;
    Device<Rule> rules;
    Device<Unit> units;
    Device<U> words, lookup, symbols, arena;
    Device<Report> reports;
    View view = src;
#define INPUT(field, n)                                                                                \
    CUDA(field.copy(src.field, src.n));                                                                \
    view.field = field.data
    INPUT(nodes, nnodes);
    INPUT(words, nwords);
    INPUT(decls, ndecls);
    INPUT(rules, nrules);
    INPUT(units, nunits);
    INPUT(lookup, nnames);
    INPUT(symbols, nsymbols);
#undef INPUT
    U batch = culean::smaller(cfg.batch, view.nunits);
    CUDA(arena.allocate(size_t(batch) * cfg.scratch));
    CUDA(reports.allocate(view.nunits));
    CUDA(cudaMemset(reports.data, 0xff, sizeof(Report) * view.nunits));
    for (U i = 0; i < view.nunits; i += batch) {
        U n = culean::smaller(batch, view.nunits - i);
        constexpr U threads = 64;
        check_batch<<<(n + threads - 1) / threads, threads>>>(view, cfg, arena.data, i, n,
                                                              reports.data);
        CUDA(cudaGetLastError());
    }
    CUDA(cudaDeviceSynchronize());
    CUDA(cudaMemcpy(out, reports.data, sizeof(Report) * view.nunits, cudaMemcpyDeviceToHost));
#undef CUDA
    return nullptr;
}
