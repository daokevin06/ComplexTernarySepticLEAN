import TernarySeptic.Spaces

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic

open MvPolynomial Module

/-- A catalecticant in dual coordinates, with a + b equal to the degree in applications. -/
def contraction (f : Polynomial →ₗ[ℂ] ℂ) (a b : ℕ) :
    Forms a →ₗ[ℂ] Forms b →ₗ[ℂ] ℂ where
  toFun D :=
    { toFun := fun H => f (D.val * H.val)
      map_add' := by
        intro H K
        change f (D.val * (H.val + K.val)) = _
        rw [mul_add, map_add]
      map_smul' := by
        intro c H
        change f (D.val * (c • H.val)) = c • f (D.val * H.val)
        rw [mul_smul_comm, map_smul] }
  map_add' := by
    intro D E
    apply LinearMap.ext
    intro H
    change f ((D.val + E.val) * H.val) = f (D.val * H.val) + f (E.val * H.val)
    rw [add_mul, map_add]
  map_smul' := by
    intro c D
    apply LinearMap.ext
    intro H
    change f ((c • D.val) * H.val) = c • f (D.val * H.val)
    rw [smul_mul_assoc, map_smul]

theorem contraction_flip (f : Polynomial →ₗ[ℂ] ℂ) (a b : ℕ) :
    (contraction f a b).flip = contraction f b a := by
  apply LinearMap.ext
  intro D
  apply LinearMap.ext
  intro H
  exact congrArg f (mul_comm H.val D.val)

theorem contraction_range (f : Polynomial →ₗ[ℂ] ℂ) (a b : ℕ) :
    LinearMap.range (contraction f a b) = (LinearMap.ker (contraction f b a)).dualAnnihilator := by
  rw [LinearMap.dualAnnihilator_ker_eq_range_flip, contraction_flip]

theorem contraction_rank_symm (f : Polynomial →ₗ[ℂ] ℂ) (a b : ℕ) :
    finrank ℂ (LinearMap.range (contraction f a b)) =
      finrank ℂ (LinearMap.range (contraction f b a)) := by
  rw [contraction_range f a b, ← LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.finrank_range_dualMap_eq_finrank_range]

def pointEval (k : ℕ) (p : Fin 3 → ℂ) : Forms k →ₗ[ℂ] ℂ :=
  (aeval p).toLinearMap.comp (homogeneousSubmodule (Fin 3) ℂ k).subtype

@[simp] theorem pointEval_apply {k : ℕ} (p : Fin 3 → ℂ) (D : Forms k) :
    pointEval k p D = eval p D.val := by
  rfl

/-- An evaluation has a complementary lift exactly when it kills the apolar system. -/
theorem lift_iff (f : Polynomial →ₗ[ℂ] ℂ) (k b : ℕ) (p : Fin 3 → ℂ) :
    (∃ D : Polynomial, D.IsHomogeneous k ∧
      ∀ H : Polynomial, H.IsHomogeneous b → f (D * H) = eval p H) ↔
    (∀ H : Polynomial, H.IsHomogeneous b →
      (∀ D : Polynomial, D.IsHomogeneous k → f (D * H) = 0) → eval p H = 0) := by
  constructor
  · rintro ⟨D, hD, h⟩ H hH hzero
    exact (h H hH).symm.trans (hzero D hD)
  intro hp
  have h : pointEval b p ∈ LinearMap.range (contraction f k b) := by
    rw [contraction_range, Submodule.mem_dualAnnihilator]
    intro H hH
    rw [pointEval_apply]
    apply hp H.val H.property
    intro D hD
    rw [mul_comm]
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hH) (⟨D, hD⟩ : Forms k)
  obtain ⟨D, hD⟩ := h
  refine ⟨D.val, D.property, fun H hH => ?_⟩
  exact (LinearMap.congr_fun hD (⟨H, hH⟩ : Forms b)).trans (pointEval_apply _ _)

/-- In particular every functional has at least five independent apolar quartics. -/
theorem quartic_kernel_dimension (f : Polynomial →ₗ[ℂ] ℂ) :
    5 ≤ finrank ℂ (LinearMap.ker (contraction f 4 3)) := by
  have he := (contraction f 4 3).finrank_range_add_finrank_ker
  have hle := (contraction f 3 4).finrank_range_add_finrank_ker
  rw [contraction_rank_symm f 4 3, finrank_forms] at he
  rw [finrank_forms] at hle
  norm_num [Nat.choose] at he hle
  omega

theorem exists_apolar_quartic (f : Polynomial →ₗ[ℂ] ℂ) :
    ∃ Q : Polynomial, Q ≠ 0 ∧ Q.IsHomogeneous 4 ∧
      ∀ D : Polynomial, D.IsHomogeneous 3 → f (Q * D) = 0 := by
  have hp : 0 < finrank ℂ (LinearMap.ker (contraction f 4 3)) :=
    lt_of_lt_of_le (by decide : 0 < 5) (quartic_kernel_dimension f)
  haveI : Nontrivial (LinearMap.ker (contraction f 4 3)) := Module.nontrivial_of_finrank_pos (R := ℂ) hp
  obtain ⟨Q, hQ⟩ := exists_ne (0 : LinearMap.ker (contraction f 4 3))
  refine ⟨Q.val.val, fun e => hQ (Subtype.ext (Subtype.ext e)), Q.val.property, ?_⟩
  intro D hD
  exact LinearMap.congr_fun (LinearMap.mem_ker.mp Q.property) (⟨D, hD⟩ : Forms 3)

end TernarySeptic
end
