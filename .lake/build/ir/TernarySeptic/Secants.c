// Lean compiler output
// Module: TernarySeptic.Secants
// Imports: Init TernarySeptic.Chord TernarySeptic.Lines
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
lean_object* l_MvPolynomial_eval_u2082Hom___at___MvPolynomial_aeval___at___TernarySeptic_pointEval_spec__3_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static lean_object* l_MvPolynomial_eval___at___TernarySeptic_Secant_row_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_MvPolynomial_eval___at___TernarySeptic_Secant_row_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_TernarySeptic_Secant_row(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_TernarySeptic_Secant_row___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_RingHom_id___at___TernarySeptic_pointEval_spec__1___lam__0___boxed(lean_object*);
lean_object* l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
lean_object* l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_4282658333____hygCtx___hyg_2_(lean_object*, lean_object*);
lean_object* l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MvPolynomial_eval___at___TernarySeptic_Secant_row_spec__0___redArg(lean_object*);
lean_object* l_TernarySeptic_pointEval(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_TernarySeptic_Secant_row___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_MvPolynomial_eval___at___TernarySeptic_Secant_row_spec__0___redArg___closed__0() {
_start:
{
lean_object* x_1; 
x_1 = lean_alloc_closure((void*)(l_RingHom_id___at___TernarySeptic_pointEval_spec__1___lam__0___boxed), 1, 0);
return x_1;
}
}
LEAN_EXPORT lean_object* l_MvPolynomial_eval___at___TernarySeptic_Secant_row_spec__0___redArg(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; 
x_2 = l_MvPolynomial_eval___at___TernarySeptic_Secant_row_spec__0___redArg___closed__0;
x_3 = lean_alloc_closure((void*)(l_MvPolynomial_eval_u2082Hom___at___MvPolynomial_aeval___at___TernarySeptic_pointEval_spec__3_spec__3___redArg___lam__0), 3, 2);
lean_closure_set(x_3, 0, x_2);
lean_closure_set(x_3, 1, x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l_MvPolynomial_eval___at___TernarySeptic_Secant_row_spec__0(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_MvPolynomial_eval___at___TernarySeptic_Secant_row_spec__0___redArg(x_2);
return x_3;
}
}
LEAN_EXPORT lean_object* l_TernarySeptic_Secant_row___lam__0(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; uint8_t x_17; 
x_7 = lean_ctor_get(x_1, 0);
lean_inc(x_7);
x_8 = lean_ctor_get(x_1, 1);
lean_inc(x_8);
lean_dec_ref(x_1);
x_9 = l_TernarySeptic_pointEval(x_2, x_3);
lean_inc_ref(x_6);
x_10 = lean_apply_1(x_9, x_6);
x_11 = lean_ctor_get(x_10, 0);
lean_inc(x_11);
x_12 = lean_ctor_get(x_10, 1);
lean_inc(x_12);
lean_dec_ref(x_10);
x_13 = lean_ctor_get(x_4, 0);
lean_inc(x_13);
x_14 = lean_ctor_get(x_4, 1);
lean_inc(x_14);
lean_dec_ref(x_4);
x_15 = l_TernarySeptic_pointEval(x_2, x_5);
x_16 = lean_apply_1(x_15, x_6);
x_17 = !lean_is_exclusive(x_16);
if (x_17 == 0)
{
lean_object* x_18; lean_object* x_19; lean_object* x_20; lean_object* x_21; lean_object* x_22; lean_object* x_23; lean_object* x_24; lean_object* x_25; lean_object* x_26; lean_object* x_27; lean_object* x_28; lean_object* x_29; lean_object* x_30; lean_object* x_31; lean_object* x_32; lean_object* x_33; lean_object* x_34; lean_object* x_35; lean_object* x_36; lean_object* x_37; 
x_18 = lean_ctor_get(x_16, 0);
x_19 = lean_ctor_get(x_16, 1);
lean_inc(x_11);
lean_inc(x_7);
x_20 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_20, 0, x_7);
lean_closure_set(x_20, 1, x_11);
lean_inc(x_12);
lean_inc(x_8);
x_21 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_21, 0, x_8);
lean_closure_set(x_21, 1, x_12);
x_22 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_4282658333____hygCtx___hyg_2_), 2, 1);
lean_closure_set(x_22, 0, x_21);
x_23 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_23, 0, x_20);
lean_closure_set(x_23, 1, x_22);
x_24 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_24, 0, x_7);
lean_closure_set(x_24, 1, x_12);
x_25 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_25, 0, x_8);
lean_closure_set(x_25, 1, x_11);
x_26 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_26, 0, x_24);
lean_closure_set(x_26, 1, x_25);
lean_inc(x_18);
lean_inc(x_13);
x_27 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_27, 0, x_13);
lean_closure_set(x_27, 1, x_18);
lean_inc(x_19);
lean_inc(x_14);
x_28 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_28, 0, x_14);
lean_closure_set(x_28, 1, x_19);
x_29 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_4282658333____hygCtx___hyg_2_), 2, 1);
lean_closure_set(x_29, 0, x_28);
x_30 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_30, 0, x_27);
lean_closure_set(x_30, 1, x_29);
x_31 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_31, 0, x_13);
lean_closure_set(x_31, 1, x_19);
x_32 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_32, 0, x_14);
lean_closure_set(x_32, 1, x_18);
x_33 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_33, 0, x_31);
lean_closure_set(x_33, 1, x_32);
x_34 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_4282658333____hygCtx___hyg_2_), 2, 1);
lean_closure_set(x_34, 0, x_30);
x_35 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_35, 0, x_23);
lean_closure_set(x_35, 1, x_34);
x_36 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_4282658333____hygCtx___hyg_2_), 2, 1);
lean_closure_set(x_36, 0, x_33);
x_37 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_37, 0, x_26);
lean_closure_set(x_37, 1, x_36);
lean_ctor_set(x_16, 1, x_37);
lean_ctor_set(x_16, 0, x_35);
return x_16;
}
else
{
lean_object* x_38; lean_object* x_39; lean_object* x_40; lean_object* x_41; lean_object* x_42; lean_object* x_43; lean_object* x_44; lean_object* x_45; lean_object* x_46; lean_object* x_47; lean_object* x_48; lean_object* x_49; lean_object* x_50; lean_object* x_51; lean_object* x_52; lean_object* x_53; lean_object* x_54; lean_object* x_55; lean_object* x_56; lean_object* x_57; lean_object* x_58; 
x_38 = lean_ctor_get(x_16, 0);
x_39 = lean_ctor_get(x_16, 1);
lean_inc(x_39);
lean_inc(x_38);
lean_dec(x_16);
lean_inc(x_11);
lean_inc(x_7);
x_40 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_40, 0, x_7);
lean_closure_set(x_40, 1, x_11);
lean_inc(x_12);
lean_inc(x_8);
x_41 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_41, 0, x_8);
lean_closure_set(x_41, 1, x_12);
x_42 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_4282658333____hygCtx___hyg_2_), 2, 1);
lean_closure_set(x_42, 0, x_41);
x_43 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_43, 0, x_40);
lean_closure_set(x_43, 1, x_42);
x_44 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_44, 0, x_7);
lean_closure_set(x_44, 1, x_12);
x_45 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_45, 0, x_8);
lean_closure_set(x_45, 1, x_11);
x_46 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_46, 0, x_44);
lean_closure_set(x_46, 1, x_45);
lean_inc(x_38);
lean_inc(x_13);
x_47 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_47, 0, x_13);
lean_closure_set(x_47, 1, x_38);
lean_inc(x_39);
lean_inc(x_14);
x_48 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_48, 0, x_14);
lean_closure_set(x_48, 1, x_39);
x_49 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_4282658333____hygCtx___hyg_2_), 2, 1);
lean_closure_set(x_49, 0, x_48);
x_50 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_50, 0, x_47);
lean_closure_set(x_50, 1, x_49);
x_51 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_51, 0, x_13);
lean_closure_set(x_51, 1, x_39);
x_52 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_1745762101____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_52, 0, x_14);
lean_closure_set(x_52, 1, x_38);
x_53 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_53, 0, x_51);
lean_closure_set(x_53, 1, x_52);
x_54 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_4282658333____hygCtx___hyg_2_), 2, 1);
lean_closure_set(x_54, 0, x_50);
x_55 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_55, 0, x_43);
lean_closure_set(x_55, 1, x_54);
x_56 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_4282658333____hygCtx___hyg_2_), 2, 1);
lean_closure_set(x_56, 0, x_53);
x_57 = lean_alloc_closure((void*)(l_Real_definition___lam__0____x40_Mathlib_Data_Real_Basic_2153608522____hygCtx___hyg_2_), 3, 2);
lean_closure_set(x_57, 0, x_46);
lean_closure_set(x_57, 1, x_56);
x_58 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_58, 0, x_55);
lean_ctor_set(x_58, 1, x_57);
return x_58;
}
}
}
LEAN_EXPORT lean_object* l_TernarySeptic_Secant_row(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; 
x_5 = lean_unsigned_to_nat(4u);
lean_inc_ref(x_4);
x_6 = l_MvPolynomial_eval___at___TernarySeptic_Secant_row_spec__0___redArg(x_4);
lean_inc_ref(x_2);
x_7 = lean_apply_1(x_6, x_2);
lean_inc_ref(x_3);
x_8 = l_MvPolynomial_eval___at___TernarySeptic_Secant_row_spec__0___redArg(x_3);
x_9 = lean_apply_1(x_8, x_2);
x_10 = lean_alloc_closure((void*)(l_TernarySeptic_Secant_row___lam__0___boxed), 6, 5);
lean_closure_set(x_10, 0, x_7);
lean_closure_set(x_10, 1, x_5);
lean_closure_set(x_10, 2, x_3);
lean_closure_set(x_10, 3, x_9);
lean_closure_set(x_10, 4, x_4);
x_11 = lean_apply_1(x_1, x_10);
return x_11;
}
}
LEAN_EXPORT lean_object* l_TernarySeptic_Secant_row___lam__0___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; 
x_7 = l_TernarySeptic_Secant_row___lam__0(x_1, x_2, x_3, x_4, x_5, x_6);
lean_dec(x_2);
return x_7;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_TernarySeptic_Chord(uint8_t builtin, lean_object*);
lean_object* initialize_TernarySeptic_Lines(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_TernarySeptic_Secants(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_TernarySeptic_Chord(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_TernarySeptic_Lines(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_MvPolynomial_eval___at___TernarySeptic_Secant_row_spec__0___redArg___closed__0 = _init_l_MvPolynomial_eval___at___TernarySeptic_Secant_row_spec__0___redArg___closed__0();
lean_mark_persistent(l_MvPolynomial_eval___at___TernarySeptic_Secant_row_spec__0___redArg___closed__0);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
