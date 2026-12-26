import TernarySeptic.Chord
import TernarySeptic.Lines

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 700000

noncomputable section
namespace TernarySeptic
open MvPolynomial Module

/-- A fixed linear choice of preimages on the image of the catalecticant. -/
theorem partial_inverse {U V : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (A : U →ₗ[ℂ] V) :
    ∃ S : V →ₗ[ℂ] U, ∀ v ∈ LinearMap.range A, A (S v) = v := by
  obtain ⟨i, hi⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨p, hp⟩ := (LinearMap.range A).subtype.exists_leftInverse_of_injective (LinearMap.range A).ker_subtype
  refine ⟨i.comp p, ?_⟩
  intro v hv
  let w : (LinearMap.range A) := ⟨v, hv⟩
  have he : p v = w := LinearMap.congr_fun hp w
  rw [LinearMap.comp_apply, he]
  exact congrArg Subtype.val (LinearMap.congr_fun hi w)

namespace Secant
abbrev Lift := Dual ℂ (Forms 4) →ₗ[ℂ] Forms 3
abbrev Pt := Fin 3 → ℂ

def row (S : Lift) (P : Polynomial) (x y : Pt) : Forms 3 :=
  S (eval y P • pointEval 4 x - eval x P • pointEval 4 y)

theorem swap (S : Lift) (P : Polynomial) (x y : Pt) :
    row S P y x = -row S P x y := by
  unfold row
  rw [← map_neg, neg_sub]

theorem polynomial_row (S : Lift) (P : Polynomial) (y : Pt) (f : Dual ℂ (Forms 3)) :
    ∃ H : Polynomial, ∀ x, f (row S P x y) = eval x H := by
  let A := (Module.evalEquiv ℂ (Forms 4)).symm (f.comp S)
  have he (x : Pt) : f (S (pointEval 4 x)) = eval x A.val := by
    rw [← pointEval_apply (k := 4) x A]
    exact (Module.apply_evalEquiv_symm_apply ℂ (Forms 4) (pointEval 4 x) (f.comp S)).symm
  refine ⟨C (eval y P) * A.val - C (eval y A.val) * P, ?_⟩
  intro x
  unfold row
  rw [map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    he, he, map_sub, map_mul, map_mul, eval_C, eval_C, mul_comm (eval x P)]

theorem polynomial_diagonal (S : Lift) (P : Polynomial) (y : Pt) :
    ∃ H : Polynomial, ∀ x, eval x (row S P x y).val = eval x H := by
  classical
  let b := formsBasis 3
  choose D hd using fun i => polynomial_row S P y (b.coord i)
  refine ⟨∑ i, D i * (b i).val, ?_⟩
  intro x
  let A := row S P x y
  change pointEval 3 x A = _
  conv_lhs => rw [← b.sum_repr A]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, map_mul, pointEval_apply, ← hd]
  rfl

theorem exists_on_line {L H : Polynomial} (hp : Prime L) (h : ¬ L ∣ H) :
    ∃ x : Pt, eval x L = 0 ∧ eval x H ≠ 0 := by
  by_contra! hall
  exact h (dvd_of_vanishes_on_reduced hp.squarefree hall)

theorem avoid_on_line {L : Polynomial} (hp : Prime L)
    {ι : Type} [Fintype ι] (A : ι → Polynomial)
    (h : ∀ i, ¬ L ∣ A i) :
    ∃ x : Pt, eval x L = 0 ∧ ∀ i, eval x (A i) ≠ 0 := by
  have hprod : ¬L ∣ ∏ i, A i := by
    intro he
    obtain ⟨i, _, hi⟩ := (hp.dvd_finset_prod_iff A).mp he
    exact h i hi
  obtain ⟨x, hx, hv⟩ := exists_on_line hp hprod
  rw [map_prod] at hv
  exact ⟨x, hx, fun i => Finset.prod_ne_zero_iff.mp hv _ (Finset.mem_univ i)⟩

theorem row_lift {F P L : Polynomial} {S : Lift}
    (hinv : ∀ v ∈ LinearMap.range (contraction (pairing F) 3 4),
      contraction (pairing F) 3 4 (S v) = v)
    (hres : ∀ A, Apolar F 4 A → ∃ c : ℂ, L ∣ A - C c * P)
    {x y : Pt} (hx : eval x L = 0) (hy : eval y L = 0)
    (D : Polynomial) (hd : D.IsHomogeneous 4) :
    pairing F ((row S P x y).val * D) = eval y P * eval x D - eval x P * eval y D := by
  let v := eval y P • pointEval 4 x - eval x P • pointEval 4 y
  have hv : v ∈ LinearMap.range (contraction (pairing F) 3 4) := by
    rw [contraction_range, Submodule.mem_dualAnnihilator]
    intro A hA
    have ha : Apolar F 4 A.val := ⟨A.property, fun B hB =>
      LinearMap.congr_fun (LinearMap.mem_ker.mp hA) (⟨B, hB⟩ : Forms 3)⟩
    obtain ⟨c, B, he⟩ := hres _ ha
    have he' : A.val = L * B + C c * P := sub_eq_iff_eq_add.mp he
    change eval y P * eval x A.val - eval x P * eval y A.val = 0
    rw [he']
    simp only [map_add, map_mul, hx, hy, zero_mul, zero_add, eval_C]
    ring
  exact LinearMap.congr_fun (hinv v hv) (⟨D, hd⟩ : Forms 4)

end Secant
end TernarySeptic
end
