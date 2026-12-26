import TernarySeptic.FiniteBase
import TernarySeptic.Lines

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySeptic
open MvPolynomial Module BaseInterpolation

namespace PlanePair

private def timesForm {q : Polynomial} {a : ℕ} (hq : q.IsHomogeneous a)
    (s t : ℕ) (h : a + s = t) : Forms s →ₗ[ℂ] Forms t where
  toFun D := ⟨q * D.val, h ▸ hq.mul (show D.val.IsHomogeneous s from D.property)⟩
  map_add' D E := Subtype.ext (mul_add q D.val E.val)
  map_smul' c D := Subtype.ext (show q * (c • D.val) = c • (q * D.val) by rw [mul_smul_comm])

private theorem twice_dim (m : ℕ) : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m.succ + 2 = (m + 2).succ by omega, Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

private theorem hilbert {a b n : ℕ} (hn : a + b ≤ n) :
    (n + 2).choose 2 + (n - a - b + 2).choose 2 =
      (n - a + 2).choose 2 + (n - b + 2).choose 2 + a * b := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show a + b + t - a = b + t by omega, show a + b + t - b = a + t by omega,
    show b + t - b = t by omega]
  nlinarith [twice_dim (a + b + t), twice_dim t, twice_dim (b + t), twice_dim (a + t)]

/-- Once the degree is at least the sum of the two degrees, the Hilbert
function of a coprime pair is the product of the degrees. -/
theorem interpolation_bound {q r : Polynomial} {a b n : ℕ}
    (hq : q.IsHomogeneous a) (hr : r.IsHomogeneous b)
    (hqn : q ≠ 0) (hrn : r ≠ 0) (hc : IsRelPrime q r)
    (hn : a + b ≤ n) (u : Finset Pt) (ht : Interpolates n u)
    (hz : ∀ p ∈ u, eval p q = 0 ∧ eval p r = 0) : u.card ≤ a * b := by
  let M := (timesForm hq (n - a) n (by omega)).coprod
    (timesForm hr (n - b) n (by omega))
  let N := (timesForm hr (n - a - b) (n - a) (by omega)).prod
    (-(timesForm hq (n - a - b) (n - b) (by omega)))
  have hi : Function.Injective N := by
    intro D E he
    have e : -(q * D.val) = -(q * E.val) := congrArg (fun z => z.2.val) he
    exact Subtype.ext (mul_left_cancel₀ hqn (neg_injective e))
  have hker : LinearMap.ker M ≤ (LinearMap.range N) := by
    rintro ⟨A, B⟩ h
    have he : q * A.val + r * B.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp h)
    have hd : r ∣ q * A.val := by
      refine ⟨-B.val, ?_⟩
      rw [mul_neg]
      exact eq_neg_of_add_eq_zero_left he
    obtain ⟨P, hp⟩ := hc.symm.dvd_of_dvd_mul_left hd
    let T : Forms (n - a - b) := ⟨homogeneousComponent (n - a - b) P,
      homogeneousComponent_mem _ _⟩
    have hA : r * T.val = A.val := by
      change r * homogeneousComponent (n - a - b) P = A.val
      rw [← homogeneousComponent_mul_left (by omega : b ≤ n - a) hr, ← hp,
        homogeneousComponent_of_mem A.property, if_pos rfl]
    have hB : -(q * T.val) = B.val := by
      apply mul_left_cancel₀ hrn
      rw [mul_neg, mul_left_comm r, hA]
      exact (eq_neg_of_add_eq_zero_right he).symm
    exact ⟨T, Prod.ext (Subtype.ext hA) (Subtype.ext hB)⟩
  have hsub : (LinearMap.range M) ≤ LinearMap.ker (restriction n u) := by
    rintro _ ⟨⟨A, B⟩, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext p
    obtain ⟨hq', hr'⟩ := hz p.val p.property
    change eval p.val (q * A.val + r * B.val) = 0
    rw [map_add, map_mul, map_mul, hq', hr', zero_mul, zero_mul, add_zero]
  have hdim := ht.dimension
  have hdimM := M.finrank_range_add_finrank_ker
  have hdimN := Submodule.finrank_mono hker
  have hle := Submodule.finrank_mono hsub
  rw [LinearMap.finrank_range_of_inj hi, finrank_forms] at hdimN
  rw [finrank_prod, finrank_forms, finrank_forms] at hdimM
  rw [finrank_forms] at hdim
  have hh := hilbert hn
  omega

end PlanePair

/-- There are only finitely many projective common zeroes of coprime
homogeneous plane equations. Representatives are chosen in the three
standard affine charts. -/
theorem finite_projective_intersection {q r : Polynomial} {a b : ℕ}
    (hq : q.IsHomogeneous a) (hr : r.IsHomogeneous b)
    (hqn : q ≠ 0) (hrn : r ≠ 0) (hc : IsRelPrime q r) :
    ∃ u : Finset (Fin 3 → ℂ),
      (∀ p ∈ u, p ≠ 0 ∧ eval p q = 0 ∧ eval p r = 0) ∧
      ∀ p : Fin 3 → ℂ, p ≠ 0 → eval p q = 0 → eval p r = 0 →
        ∃ v ∈ u, ∃ c : ℂ, c ≠ 0 ∧ p = c • v := by
  classical
  let U (i : Fin 3) := {p : Pt | p i = 1 ∧ eval p q = 0 ∧ eval p r = 0}
  have hfin (i : Fin 3) : (U i).Finite := by
    by_contra hi
    have hs : Separated (U i) := by
      intro p hp y hy hpy
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hpy
      refine ⟨X j - C (y j) * X i,
        (isHomogeneous_X ℂ j).sub (isHomogeneous_C_mul_X _ _), ?_, ?_⟩
      · rw [map_sub, map_mul, eval_X, eval_C, eval_X, hp.1, mul_one]
        exact sub_ne_zero.mpr hj
      · rw [map_sub, map_mul, eval_X, eval_C, eval_X, hy.1, mul_one, sub_self]
    obtain ⟨u, hu, hcard, ht⟩ := ordinary hi hs (a + b + a * b)
    have he := PlanePair.interpolation_bound hq hr hqn hrn hc (by omega : a + b ≤ a + b + a * b)
      u ht (fun _ h => (hu h).2)
    omega
  have hs := Set.finite_iUnion hfin
  refine ⟨hs.toFinset, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs.mem_toFinset.mp hp)
    refine ⟨?_, hi.2⟩
    intro h
    have hz : p i = 0 := congrFun h i
    exact zero_ne_one (hz.symm.trans hi.1)
  intro p hp hpq hpr
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
  change p i ≠ 0 at hi
  refine ⟨(p i)⁻¹ • p, hs.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i, ?_⟩),
    p i, hi, (smul_inv_smul₀ hi p).symm⟩
  refine ⟨inv_mul_cancel₀ hi, ?_, ?_⟩
  · rw [eval_smul_of_homogeneous hq, hpq, mul_zero]
  · rw [eval_smul_of_homogeneous hr, hpr, mul_zero]

end TernarySeptic

end
