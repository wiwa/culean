#include "kernel.cuh"
#include <memory>
#include <new>

#ifdef __CUDACC__
static const char *gpu(const View &, const Config &, Report *);
#endif

extern "C" const char *culean_check(const View *v, const Config *c, Report *results) {
    if (!v->nunits || !v->nnodes || !c->batch || !c->scratch || !c->depth)
        return "invalid launch parameters";
    if (c->gpu) {
#ifdef __CUDACC__
        return gpu(*v, *c, results);
#else
        return "this build has no CUDA support";
#endif
    }
    std::unique_ptr<U[]> space(new (std::nothrow) U[c->scratch]);
    if (!space) return "unable to allocate host scratch";
    for (U i = 0; i < v->nunits; ++i) results[i] = culean::check(*v, *c, space.get(), i);
    return nullptr;
}
