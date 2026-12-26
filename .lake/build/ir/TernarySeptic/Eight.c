// Lean compiler output
// Module: TernarySeptic.Eight
// Imports: Init TernarySeptic.EightExterior TernarySeptic.EightQuintic TernarySeptic.Restriction TernarySeptic.ChooseChord TernarySeptic.InteriorChord TernarySeptic.InteriorSmooth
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
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_TernarySeptic_EightExterior(uint8_t builtin, lean_object*);
lean_object* initialize_TernarySeptic_EightQuintic(uint8_t builtin, lean_object*);
lean_object* initialize_TernarySeptic_Restriction(uint8_t builtin, lean_object*);
lean_object* initialize_TernarySeptic_ChooseChord(uint8_t builtin, lean_object*);
lean_object* initialize_TernarySeptic_InteriorChord(uint8_t builtin, lean_object*);
lean_object* initialize_TernarySeptic_InteriorSmooth(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_TernarySeptic_Eight(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_TernarySeptic_EightExterior(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_TernarySeptic_EightQuintic(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_TernarySeptic_Restriction(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_TernarySeptic_ChooseChord(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_TernarySeptic_InteriorChord(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_TernarySeptic_InteriorSmooth(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
