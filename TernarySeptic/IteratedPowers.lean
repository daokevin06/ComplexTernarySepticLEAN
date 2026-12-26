import TernarySeptic.DifferentialPowers

set_option autoImplicit false
set_option warningAsError true

namespace TernarySeptic

noncomputable section

def derivativeWord : List (Fin 3) → Polynomial → Polynomial
  | [] => id
  | i :: w => fun F => coordinateDerivative i (derivativeWord w F)

theorem coordinateDerivative_C_mul (i : Fin 3) (c : ℂ) (F : Polynomial) :
    coordinateDerivative i (MvPolynomial.C c * F) =
      MvPolynomial.C c * coordinateDerivative i F := by
  simp [coordinateDerivative]

-- Use a scalar-valued recursive coefficient to avoid differentiating
-- polynomial expressions that are constant only propositionally.
def wordCoefficient (a : Fin 3 → ℂ) : List (Fin 3) → ℕ → ℂ
  | [], _ => 1
  | i :: w, n => wordCoefficient a w n * (n - w.length : ℕ) * a i

theorem derivativeWord_linearForm_pow (a : Fin 3 → ℂ)
    (w : List (Fin 3)) (n : ℕ) :
    derivativeWord w (linearForm a ^ n) =
      MvPolynomial.C (wordCoefficient a w n) *
        linearForm a ^ (n - w.length) := by
  induction w with
  | nil => simp [derivativeWord, wordCoefficient]
  | cons i w ih =>
    change coordinateDerivative i (derivativeWord w (linearForm a ^ n)) = _
    rw [ih, coordinateDerivative_C_mul, partial_linearForm_pow]
    simp only [wordCoefficient, List.length_cons, map_mul, map_natCast]
    rw [show n - (w.length + 1) = n - w.length - 1 by omega]
    ring

end

end TernarySeptic
