// Lean compiler output
// Module: TernarySeptic.DifferentialEvaluation
// Imports: Init TernarySeptic.IteratedPowers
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
static lean_object* l_TernarySeptic_multiIndexWord___closed__0;
static lean_object* l_TernarySeptic_multiIndexWord___closed__2;
static lean_object* l_TernarySeptic_multiIndexWord___closed__1;
lean_object* l_List_replicateTR___redArg(lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_TernarySeptic_multiIndexWord(lean_object*);
static lean_object* _init_l_TernarySeptic_multiIndexWord___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; lean_object* x_3; 
x_1 = lean_unsigned_to_nat(3u);
x_2 = lean_unsigned_to_nat(0u);
x_3 = lean_nat_mod(x_2, x_1);
return x_3;
}
}
static lean_object* _init_l_TernarySeptic_multiIndexWord___closed__1() {
_start:
{
lean_object* x_1; lean_object* x_2; lean_object* x_3; 
x_1 = lean_unsigned_to_nat(3u);
x_2 = lean_unsigned_to_nat(1u);
x_3 = lean_nat_mod(x_2, x_1);
return x_3;
}
}
static lean_object* _init_l_TernarySeptic_multiIndexWord___closed__2() {
_start:
{
lean_object* x_1; lean_object* x_2; lean_object* x_3; 
x_1 = lean_unsigned_to_nat(3u);
x_2 = lean_unsigned_to_nat(2u);
x_3 = lean_nat_mod(x_2, x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l_TernarySeptic_multiIndexWord(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; 
x_2 = l_TernarySeptic_multiIndexWord___closed__0;
lean_inc_ref(x_1);
x_3 = lean_apply_1(x_1, x_2);
x_4 = l_List_replicateTR___redArg(x_3, x_2);
x_5 = l_TernarySeptic_multiIndexWord___closed__1;
lean_inc_ref(x_1);
x_6 = lean_apply_1(x_1, x_5);
x_7 = l_List_replicateTR___redArg(x_6, x_5);
x_8 = l_List_appendTR___redArg(x_4, x_7);
x_9 = l_TernarySeptic_multiIndexWord___closed__2;
x_10 = lean_apply_1(x_1, x_9);
x_11 = l_List_replicateTR___redArg(x_10, x_9);
x_12 = l_List_appendTR___redArg(x_8, x_11);
return x_12;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_TernarySeptic_IteratedPowers(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_TernarySeptic_DifferentialEvaluation(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_TernarySeptic_IteratedPowers(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_TernarySeptic_multiIndexWord___closed__0 = _init_l_TernarySeptic_multiIndexWord___closed__0();
lean_mark_persistent(l_TernarySeptic_multiIndexWord___closed__0);
l_TernarySeptic_multiIndexWord___closed__1 = _init_l_TernarySeptic_multiIndexWord___closed__1();
lean_mark_persistent(l_TernarySeptic_multiIndexWord___closed__1);
l_TernarySeptic_multiIndexWord___closed__2 = _init_l_TernarySeptic_multiIndexWord___closed__2();
lean_mark_persistent(l_TernarySeptic_multiIndexWord___closed__2);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
