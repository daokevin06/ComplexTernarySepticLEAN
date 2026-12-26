import TernarySeptic.Basic

set_option autoImplicit false
set_option warningAsError true

namespace TernarySeptic

open scoped BigOperators

theorem rankLE_smul {F : Polynomial} {r : ℕ}
    (h : RankLE F r) (b : ℂ) : RankLE (MvPolynomial.C b * F) r := by
  obtain ⟨c, a, h⟩ := h
  refine ⟨fun i => b * c i, a, ?_⟩
  rw [h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, mul_assoc]

theorem witness_septic : Septic witness := by
  have hx := MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)
  have hy := MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)
  have hz := MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)
  exact ((hx.mul (hy.pow 2)).mul (hz.pow 4)).add ((hy.pow 6).mul hz)

theorem maximum_of_bounds
    (upper : ∀ F : Polynomial, Septic F → RankLE F 17)
    (lower : ¬ RankLE witness 16) : MaximumIs17 :=
  ⟨upper, ⟨witness, witness_septic, lower⟩⟩

end TernarySeptic
