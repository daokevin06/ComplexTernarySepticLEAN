// Lean compiler output
// Module: TernarySeptic.ApolarEvaluation
// Imports: Init TernarySeptic.DifferentialEvaluation
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
LEAN_EXPORT lean_object* l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_fallingFactor_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_TernarySeptic_fallingFactor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_wordValue_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* l_TernarySeptic_fallingFactor___closed__0;
LEAN_EXPORT lean_object* l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_fallingFactor_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_wordValue_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_wordValue_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Complex_ofReal(lean_object*);
extern lean_object* l_Real_definition____x40_Mathlib_Data_Real_Basic_6358291____hygCtx___hyg_2_;
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_fallingFactor_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_TernarySeptic_fallingFactor___boxed(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_TernarySeptic_wordValue(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_fallingFactor_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_wordValue_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_4282658333____hygCtx___hyg_2_(lean_object*, lean_object*);
lean_object* l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_cast___at___TernarySeptic_wordCoefficient_spec__0(lean_object*);
static lean_object* _init_l_TernarySeptic_fallingFactor___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_Real_definition____x40_Mathlib_Data_Real_Basic_6358291____hygCtx___hyg_2_;
x_2 = l_Complex_ofReal(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_TernarySeptic_fallingFactor(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; uint8_t x_4; 
x_3 = lean_unsigned_to_nat(0u);
x_4 = lean_nat_dec_eq(x_2, x_3);
if (x_4 == 1)
{
lean_object* x_5; 
x_5 = l_TernarySeptic_fallingFactor___closed__0;
return x_5;
}
else
{
lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; uint8_t x_13; 
x_6 = lean_unsigned_to_nat(1u);
x_7 = lean_nat_sub(x_2, x_6);
x_8 = l_TernarySeptic_fallingFactor(x_1, x_7);
x_9 = lean_ctor_get(x_8, 0);
lean_inc(x_9);
x_10 = lean_ctor_get(x_8, 1);
lean_inc(x_10);
lean_dec_ref(x_8);
x_11 = lean_nat_sub(x_1, x_7);
lean_dec(x_7);
x_12 = l_Nat_cast___at___TernarySeptic_wordCoefficient_spec__0(x_11);
x_13 = !lean_is_exclusive(x_12);
if (x_13 == 0)
{
lean_object* x_14; lean_object* x_15; lean_object* x_16; lean_object* x_17; lean_object* x_18; lean_object* x_19; lean_object* x_20; lean_object* x_21; lean_object* x_22; 
x_14 = lean_ctor_get(x_12, 0);
x_15 = lean_ctor_get(x_12, 1);
lean_inc(x_14);
lean_inc(x_9);
x_16 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_16, 0, x_9);
lean_closure_set(x_16, 1, x_14);
lean_inc(x_15);
lean_inc(x_10);
x_17 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_17, 0, x_10);
lean_closure_set(x_17, 1, x_15);
x_18 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_4282658333____hygCtx___hyg_2_), 2, 1);
lean_closure_set(x_18, 0, x_17);
x_19 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_19, 0, x_16);
lean_closure_set(x_19, 1, x_18);
x_20 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_20, 0, x_9);
lean_closure_set(x_20, 1, x_15);
x_21 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_21, 0, x_10);
lean_closure_set(x_21, 1, x_14);
x_22 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_22, 0, x_20);
lean_closure_set(x_22, 1, x_21);
lean_ctor_set(x_12, 1, x_22);
lean_ctor_set(x_12, 0, x_19);
return x_12;
}
else
{
lean_object* x_23; lean_object* x_24; lean_object* x_25; lean_object* x_26; lean_object* x_27; lean_object* x_28; lean_object* x_29; lean_object* x_30; lean_object* x_31; lean_object* x_32; 
x_23 = lean_ctor_get(x_12, 0);
x_24 = lean_ctor_get(x_12, 1);
lean_inc(x_24);
lean_inc(x_23);
lean_dec(x_12);
lean_inc(x_23);
lean_inc(x_9);
x_25 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_25, 0, x_9);
lean_closure_set(x_25, 1, x_23);
lean_inc(x_24);
lean_inc(x_10);
x_26 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_26, 0, x_10);
lean_closure_set(x_26, 1, x_24);
x_27 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_4282658333____hygCtx___hyg_2_), 2, 1);
lean_closure_set(x_27, 0, x_26);
x_28 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_28, 0, x_25);
lean_closure_set(x_28, 1, x_27);
x_29 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_29, 0, x_9);
lean_closure_set(x_29, 1, x_24);
x_30 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_30, 0, x_10);
lean_closure_set(x_30, 1, x_23);
x_31 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_31, 0, x_29);
lean_closure_set(x_31, 1, x_30);
x_32 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_32, 0, x_28);
lean_ctor_set(x_32, 1, x_31);
return x_32;
}
}
}
}
LEAN_EXPORT lean_object* l_TernarySeptic_fallingFactor___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_TernarySeptic_fallingFactor(x_1, x_2);
lean_dec(x_2);
lean_dec(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l_TernarySeptic_wordValue(lean_object* x_1, lean_object* x_2) {
_start:
{
if (lean_obj_tag(x_2) == 0)
{
lean_object* x_3; 
lean_dec_ref(x_1);
x_3 = l_TernarySeptic_fallingFactor___closed__0;
return x_3;
}
else
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; uint8_t x_10; 
x_4 = lean_ctor_get(x_2, 0);
lean_inc(x_4);
x_5 = lean_ctor_get(x_2, 1);
lean_inc(x_5);
lean_dec_ref(x_2);
lean_inc_ref(x_1);
x_6 = lean_apply_1(x_1, x_4);
x_7 = lean_ctor_get(x_6, 0);
lean_inc(x_7);
x_8 = lean_ctor_get(x_6, 1);
lean_inc(x_8);
lean_dec_ref(x_6);
x_9 = l_TernarySeptic_wordValue(x_1, x_5);
x_10 = !lean_is_exclusive(x_9);
if (x_10 == 0)
{
lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; lean_object* x_17; lean_object* x_18; lean_object* x_19; 
x_11 = lean_ctor_get(x_9, 0);
x_12 = lean_ctor_get(x_9, 1);
lean_inc(x_11);
lean_inc(x_7);
x_13 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_13, 0, x_7);
lean_closure_set(x_13, 1, x_11);
lean_inc(x_12);
lean_inc(x_8);
x_14 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_14, 0, x_8);
lean_closure_set(x_14, 1, x_12);
x_15 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_4282658333____hygCtx___hyg_2_), 2, 1);
lean_closure_set(x_15, 0, x_14);
x_16 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_16, 0, x_13);
lean_closure_set(x_16, 1, x_15);
x_17 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_17, 0, x_7);
lean_closure_set(x_17, 1, x_12);
x_18 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_18, 0, x_8);
lean_closure_set(x_18, 1, x_11);
x_19 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_19, 0, x_17);
lean_closure_set(x_19, 1, x_18);
lean_ctor_set(x_9, 1, x_19);
lean_ctor_set(x_9, 0, x_16);
return x_9;
}
else
{
lean_object* x_20; lean_object* x_21; lean_object* x_22; lean_object* x_23; lean_object* x_24; lean_object* x_25; lean_object* x_26; lean_object* x_27; lean_object* x_28; lean_object* x_29; 
x_20 = lean_ctor_get(x_9, 0);
x_21 = lean_ctor_get(x_9, 1);
lean_inc(x_21);
lean_inc(x_20);
lean_dec(x_9);
lean_inc(x_20);
lean_inc(x_7);
x_22 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_22, 0, x_7);
lean_closure_set(x_22, 1, x_20);
lean_inc(x_21);
lean_inc(x_8);
x_23 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_23, 0, x_8);
lean_closure_set(x_23, 1, x_21);
x_24 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_4282658333____hygCtx___hyg_2_), 2, 1);
lean_closure_set(x_24, 0, x_23);
x_25 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_25, 0, x_22);
lean_closure_set(x_25, 1, x_24);
x_26 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_26, 0, x_7);
lean_closure_set(x_26, 1, x_21);
x_27 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_27, 0, x_8);
lean_closure_set(x_27, 1, x_20);
x_28 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_28, 0, x_26);
lean_closure_set(x_28, 1, x_27);
x_29 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_29, 0, x_25);
lean_ctor_set(x_29, 1, x_28);
return x_29;
}
}
}
}
LEAN_EXPORT lean_object* l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_fallingFactor_match__1_splitter___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; uint8_t x_5; 
x_4 = lean_unsigned_to_nat(0u);
x_5 = lean_nat_dec_eq(x_1, x_4);
if (x_5 == 1)
{
lean_dec(x_3);
lean_inc(x_2);
return x_2;
}
else
{
lean_object* x_6; lean_object* x_7; lean_object* x_8; 
x_6 = lean_unsigned_to_nat(1u);
x_7 = lean_nat_sub(x_1, x_6);
x_8 = lean_apply_1(x_3, x_7);
return x_8;
}
}
}
LEAN_EXPORT lean_object* l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_fallingFactor_match__1_splitter(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_fallingFactor_match__1_splitter___redArg(x_2, x_3, x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_fallingFactor_match__1_splitter___redArg___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_fallingFactor_match__1_splitter___redArg(x_1, x_2, x_3);
lean_dec(x_2);
lean_dec(x_1);
return x_4;
}
}
LEAN_EXPORT lean_object* l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_fallingFactor_match__1_splitter___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_fallingFactor_match__1_splitter(x_1, x_2, x_3, x_4);
lean_dec(x_3);
lean_dec(x_2);
return x_5;
}
}
LEAN_EXPORT lean_object* l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_wordValue_match__1_splitter___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
if (lean_obj_tag(x_1) == 0)
{
lean_dec(x_3);
lean_inc(x_2);
return x_2;
}
else
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; 
x_4 = lean_ctor_get(x_1, 0);
lean_inc(x_4);
x_5 = lean_ctor_get(x_1, 1);
lean_inc(x_5);
lean_dec_ref(x_1);
x_6 = lean_apply_2(x_3, x_4, x_5);
return x_6;
}
}
}
LEAN_EXPORT lean_object* l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_wordValue_match__1_splitter(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_wordValue_match__1_splitter___redArg(x_2, x_3, x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_wordValue_match__1_splitter___redArg___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_wordValue_match__1_splitter___redArg(x_1, x_2, x_3);
lean_dec(x_2);
return x_4;
}
}
LEAN_EXPORT lean_object* l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_wordValue_match__1_splitter___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l___private_TernarySeptic_ApolarEvaluation_0__TernarySeptic_wordValue_match__1_splitter(x_1, x_2, x_3, x_4);
lean_dec(x_3);
return x_5;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_TernarySeptic_DifferentialEvaluation(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_TernarySeptic_ApolarEvaluation(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_TernarySeptic_DifferentialEvaluation(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_TernarySeptic_fallingFactor___closed__0 = _init_l_TernarySeptic_fallingFactor___closed__0();
lean_mark_persistent(l_TernarySeptic_fallingFactor___closed__0);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
