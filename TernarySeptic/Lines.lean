import TernarySeptic.Pairing
import TernarySeptic.Spaces

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySeptic

open MvPolynomial Module

/-- A degree-seven test space cut out by evaluations can be cut out by at most
its codimension many of those evaluations, with arbitrary padding if needed. -/
theorem finite_test_set (W : Submodule ℂ (Forms 7))
    (sep : ∀ D : Forms 7, D ∉ W → ∃ p : Fin 3 → ℂ,
      (∀ B ∈ W, eval p B.val = 0) ∧ eval p D.val ≠ 0)
    (n : ℕ) (S : Submodule ℂ (Forms 7)) (hWS : W ≤ S)
    (hd : finrank ℂ S ≤ finrank ℂ W + n) :
    ∃ p : Fin n → Fin 3 → ℂ, ∀ D ∈ S, (∀ i, eval (p i) D.val = 0) → D ∈ W := by
  induction n generalizing S with
  | zero =>
    have he : W = S := Submodule.eq_of_le_of_finrank_le hWS hd
    exact ⟨fun _ => 0, fun _ h _ => he.symm ▸ h⟩
  | succ n ih =>
    by_cases hSW : S ≤ W
    · exact ⟨fun _ => 0, fun _ h _ => hSW h⟩
    obtain ⟨D, hD, hDW⟩ : ∃ D ∈ S, D ∉ W := Set.not_subset.mp hSW
    obtain ⟨p, hp, hpD⟩ := sep D hDW
    let L : Forms 7 →ₗ[ℂ] ℂ := (aeval (R := ℂ) p).toLinearMap.comp
      (homogeneousSubmodule (Fin 3) ℂ 7).subtype
    have hlt : S ⊓ LinearMap.ker L < S := by
      refine lt_of_le_not_ge inf_le_left (fun h => hpD ?_)
      exact (h hD).2
    have hW : W ≤ S ⊓ LinearMap.ker L :=
      le_inf hWS (fun A hA => LinearMap.mem_ker.mpr (hp A hA))
    have hr := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨q, hq⟩ := ih _ hW (by omega)
    refine ⟨Fin.cons p q, ?_⟩
    intro A hA h
    exact hq A ⟨hA, LinearMap.mem_ker.mpr (h 0)⟩ (fun i => h i.succ)

/-- If all tests in a space are apolar and its common zeroes recover that
space in degree seven, its codimension bounds the rank. -/
theorem rankLE_of_test_space {F : Polynomial} (hF : Septic F)
    (W : Submodule ℂ (Forms 7))
    (hap : ∀ D ∈ W, pairing F D.val = 0)
    (hzero : ∀ D : Forms 7, (∀ p : Fin 3 → ℂ,
      (∀ B ∈ W, eval p B.val = 0) → eval p D.val = 0) → D ∈ W)
    {n : ℕ} (hd : 36 ≤ finrank ℂ W + n) : RankLE F n := by
  have sep : ∀ D : Forms 7, D ∉ W → ∃ p : Fin 3 → ℂ,
      (∀ B ∈ W, eval p B.val = 0) ∧ eval p D.val ≠ 0 := by
    intro D hD
    by_contra h
    exact hD (hzero D (fun p hp => by
      by_contra hn
      exact h ⟨p, hp, hn⟩))
  obtain ⟨p, hp⟩ := finite_test_set W sep n ⊤ le_top (by
    rw [finrank_top, finrank_forms]
    exact hd)
  apply rankLE_of_apolar hF p
  intro D hD h
  exact hap _ (hp ⟨D, hD⟩ Submodule.mem_top h)

theorem homogeneousComponent_mul_left {a d : ℕ} (ha : a ≤ d)
    {q : Polynomial} (hq : q.IsHomogeneous a) (R : Polynomial) :
    homogeneousComponent d (q * R) = q * homogeneousComponent (d - a) R := by
  induction R using MvPolynomial.induction_on' with
  | monomial m c =>
    have hm := isHomogeneous_monomial (σ := Fin 3) c (d := m) rfl
    rw [homogeneousComponent_of_mem (hq.mul hm), homogeneousComponent_of_mem hm]
    split_ifs <;> first | rfl | omega | exact (mul_zero _).symm
  | add A B hA hB =>
    rw [mul_add, map_add, map_add, hA, hB, mul_add]

theorem dvd_of_vanishes_on_reduced {q D : Polynomial} (hs : Squarefree q)
    (h : ∀ p : Fin 3 → ℂ, eval p q = 0 → eval p D = 0) : q ∣ D := by
  have hm : D ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {q})) := by
    exact fun p hp => h p (hp q (Ideal.mem_span_singleton_self q))
  rw [vanishingIdeal_zeroLocus_eq_radical] at hm
  obtain ⟨n, hn⟩ := hm
  exact hs.isRadical n D (Ideal.mem_span_singleton.mp hn)

/-- Multiplication by a fixed form into the degree-seven piece. -/
def toSeventhDegree {a : ℕ} (ha : a ≤ 7) {q : Polynomial}
    (hq : q.IsHomogeneous a) : Forms (7 - a) →ₗ[ℂ] Forms 7 :=
  { toFun := fun D => ⟨q * D.val, by
        have h := hq.mul (show D.val.IsHomogeneous (7 - a) from D.property)
        rw [Nat.add_sub_of_le ha] at h
        exact h⟩
    map_add' := fun D E => Subtype.ext (mul_add q D.val E.val)
    map_smul' := fun c D => Subtype.ext (show q * (c • D.val) = c • (q * D.val) by rw [mul_smul_comm]) }

/-- A squarefree apolar equation gives a bound by the degree-seven Hilbert
function of its zero set. -/
theorem rankLE_of_reduced {F q : Polynomial} {a : ℕ} (hF : Septic F)
    (ha : a ≤ 7) (hq : q.IsHomogeneous a) (hs : Squarefree q)
    (hap : ∀ D : Polynomial, D.IsHomogeneous (7 - a) → pairing F (q * D) = 0) :
    RankLE F (36 - (7 - a + 2).choose 2) := by
  let M := toSeventhDegree ha hq
  have hinj : Function.Injective M := by
    intro A B h
    exact Subtype.ext (mul_left_cancel₀ hs.ne_zero (congrArg Subtype.val h))
  apply rankLE_of_test_space hF (LinearMap.range M)
  · rintro D ⟨A, rfl⟩
    exact hap _ A.property
  · intro D hD
    have hdiv : q ∣ D.val := by
      apply dvd_of_vanishes_on_reduced hs
      intro p hp
      apply hD p
      rintro B ⟨A, rfl⟩
      change eval p (q * A.val) = 0
      rw [map_mul, hp, zero_mul]
    obtain ⟨R, hR⟩ := hdiv
    refine ⟨⟨homogeneousComponent (7 - a) R, homogeneousComponent_mem _ _⟩, ?_⟩
    apply Subtype.ext
    change q * homogeneousComponent (7 - a) R = D.val
    rw [← homogeneousComponent_mul_left ha hq, ← hR, homogeneousComponent_of_mem D.property,
      if_pos rfl]
  · rw [LinearMap.finrank_range_of_inj hinj, finrank_forms]
    omega

theorem squarefree_of_linear {q : Polynomial} (hq : q.IsHomogeneous 1) (hn : q ≠ 0) :
    Squarefree q := by
  intro u hu
  obtain ⟨v, hv⟩ := hu
  have hne : u * u * v ≠ 0 := hv ▸ hn
  obtain ⟨huu, hv'⟩ := mul_ne_zero_iff.mp hne
  have hu' := (mul_ne_zero_iff.mp huu).1
  have hd := hq.totalDegree hn
  rw [hv, totalDegree_mul_of_isDomain huu hv', totalDegree_mul_of_isDomain hu' hu'] at hd
  have hc : u = C (u.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  have h0 : u.coeff 0 ≠ 0 := fun h => hu' (hc.trans (by rw [h, map_zero]))
  exact isUnit_iff_eq_C_of_isReduced.mpr ⟨_, isUnit_iff_ne_zero.mpr h0, hc⟩

theorem rankLE_of_apolar_line {F q : Polynomial} (hF : Septic F)
    (hq : q.IsHomogeneous 1) (hn : q ≠ 0)
    (hap : ∀ D : Polynomial, D.IsHomogeneous 6 → pairing F (q * D) = 0) :
    RankLE F 8 :=
  rankLE_of_reduced hF (by decide : 1 ≤ 7) hq (squarefree_of_linear hq hn) hap

theorem rankLE_of_reduced_conic {F q : Polynomial} (hF : Septic F)
    (hq : q.IsHomogeneous 2) (hs : Squarefree q)
    (hap : ∀ D : Polynomial, D.IsHomogeneous 5 → pairing F (q * D) = 0) :
    RankLE F 15 :=
  rankLE_of_reduced hF (by decide : 2 ≤ 7) hq hs hap

end TernarySeptic

end
