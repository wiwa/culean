cmake_minimum_required(VERSION 3.24)
project(culean_kernel LANGUAGES CXX)
option(CULEAN_CUDA "Build the GPU entry point" ON)
if(CULEAN_CUDA)
  enable_language(CUDA)
  add_library(culean_kernel SHARED launch.cu)
  target_compile_features(culean_kernel PRIVATE cuda_std_17)
  target_compile_options(culean_kernel PRIVATE $<$<COMPILE_LANGUAGE:CUDA>:-lineinfo>)
else()
  add_library(culean_kernel SHARED host.cpp)
endif()
target_compile_features(culean_kernel PRIVATE cxx_std_17)
set_target_properties(culean_kernel PROPERTIES
  WINDOWS_EXPORT_ALL_SYMBOLS ON
  LIBRARY_OUTPUT_DIRECTORY_RELEASE "${CMAKE_BINARY_DIR}"
  RUNTIME_OUTPUT_DIRECTORY_RELEASE "${CMAKE_BINARY_DIR}"
  ARCHIVE_OUTPUT_DIRECTORY_RELEASE "${CMAKE_BINARY_DIR}")
