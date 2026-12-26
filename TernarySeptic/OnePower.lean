import TernarySeptic.Tangent

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic

open MvPolynomial SimpleQuarticBase

namespace OnePower

abbrev Point := Fin 3 → ℂ

private theorem lift_choice {F : Polynomial} {ξ : Point} {ι : Type} [Finite ι]
    (L : ι → Polynomial →ₗ[ℂ] ℂ) (hξ : ∃ A, Lifts F 4 A ξ)
    (h : ∀ k, ∃ A, Lifts F 4 A ξ ∧ L k A ≠ 0) :
    ∃ A, Lifts F 4 A ξ ∧ ∀ k, L k A ≠ 0 := by
  obtain ⟨A, ha⟩ := hξ
  let U := {k : ι // L k A = 0}
  have hu (k : U) : ∃ B, Apolar F 4 B ∧ L k.val B ≠ 0 := by
    obtain ⟨B, hb, hn⟩ := h k.val
    refine ⟨B - A, ⟨hb.1.sub ha.1, ?_⟩, ?_⟩
    · intro D hd
      rw [sub_mul, map_sub, hb.2 D hd, ha.2 D hd, sub_self]
    · rw [map_sub, k.property, sub_zero]
      exact hn
  obtain ⟨B, hb, hne⟩ := avoid_tests (fun k : U => L k.val) hu
  obtain ⟨bad, hbad⟩ := exceptions L A B
    (fun k => or_iff_not_imp_left.mpr (fun e => hne ⟨k, not_not.mp e⟩))
  obtain ⟨t, ht⟩ := bad.finite_toSet.exists_notMem
  refine ⟨_, ha.add_apolar (A := C t * B) ⟨hb.1.C_mul _, ?_⟩, hbad t ht⟩
  intro D hd
  rw [mul_assoc, ← MvPolynomial.smul_eq_C_mul, map_smul, hb.2 D hd, smul_zero]

def Repairs (F : Polynomial) (ξ p : Point) (A : Polynomial) : Prop :=
  eval p A ≠ 0 ∨ ∃ B, Apolar F 4 B ∧ eval ξ B = 0 ∧
    ∃ i j, minor p i j B A ≠ 0

theorem repair_by_value {F E : Polynomial} {ξ p : Point} (ha : ∃ A, Lifts F 4 A ξ)
    (he : Lifts F 3 E p) (hn : eval ξ E ≠ 0) :
    ∃ A, Lifts F 4 A ξ ∧ Repairs F ξ p A := by
  obtain ⟨A, hA⟩ := ha
  refine ⟨A, hA, Or.inl ?_⟩
  rw [hA.reciprocity (by decide) he]
  exact hn

private theorem repair_by_minor {F B A : Polynomial} {ξ p : Point} {i j : Fin 3}
    (hr : ∃ R, Lifts F 4 R ξ) (ha : Apolar F 4 A) (hb : Apolar F 4 B)
    (hz : eval ξ B = 0) (ht : minor p i j B A ≠ 0) :
    ∃ R, Lifts F 4 R ξ ∧ Repairs F ξ p R := by
  obtain ⟨R, hR⟩ := hr
  by_cases he : minor p i j B R = 0
  · refine ⟨R + A, hR.add_apolar ha, Or.inr ⟨B, hb, hz, i, j, ?_⟩⟩
    rw [map_add, he, zero_add]
    exact ht
  exact ⟨R, hR, Or.inr ⟨B, hb, hz, i, j, he⟩⟩

theorem repair_simple {F B A : Polynomial} {ξ p : Point} {i j : Fin 3}
    (hr : ∃ R, Lifts F 4 R ξ) (ha : Apolar F 4 A) (hb : Apolar F 4 B)
    (ht : minor p i j B A ≠ 0) :
    ∃ R, Lifts F 4 R ξ ∧ Repairs F ξ p R := by
  by_cases he : eval ξ B = 0
  · exact repair_by_minor hr ha hb he ht
  let c := -eval ξ A / eval ξ B
  have hz : eval ξ (A + C c * B) = 0 := by
    rw [map_add, map_mul, eval_C, show c = -eval ξ A / eval ξ B from rfl,
      div_mul_cancel₀ _ he, add_neg_cancel]
  apply repair_by_minor (i := j) (j := i) hr hb (ha.pencil hb c) hz
  intro h
  apply ht
  change eval p (pderiv j (A + C c * B) * pderiv i B -
      pderiv i (A + C c * B) * pderiv j B) = 0 at h
  change eval p (pderiv i B * pderiv j A - pderiv j B * pderiv i A) = 0
  simp only [map_add, pderiv_C_mul, map_sub, map_mul] at h ⊢
  linear_combination h

theorem repair_by_tangent {F B E : Polynomial} {ξ p v : Point} {i : Fin 3}
    (hr : ∃ R, Lifts F 4 R ξ) (hb : Apolar F 4 B)
    (hz : eval ξ B = 0) (hi : eval p (pderiv i B) ≠ 0)
    (he : E.IsHomogeneous 3) (hn : eval ξ E ≠ 0)
    (ht : ∀ A : Polynomial, A.IsHomogeneous 4 → pairing F (E * A) = tangentEval p v A) :
    ∃ R, Lifts F 4 R ξ ∧ Repairs F ξ p R := by
  obtain ⟨R, hR⟩ := hr
  have htB : tangentEval p v B = 0 := by
    rw [← ht B hb.1, mul_comm, hb.2 E he]
  have htR : tangentEval p v R ≠ 0 := by
    rw [← ht R hR.1, mul_comm, hR.2 E he]
    exact hn
  refine ⟨R, hR, Or.inr ⟨B, hb, hz, i, ?_⟩⟩
  by_contra! h
  have heq : eval p (pderiv i B) * tangentEval p v R =
      eval p (pderiv i R) * tangentEval p v B := by
    change eval p (pderiv i B) * (∑ j, v j * eval p (pderiv j R)) =
      eval p (pderiv i R) * (∑ j, v j * eval p (pderiv j B))
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hj : eval p (pderiv i B * pderiv j R - pderiv j B * pderiv i R) = 0 := h j
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at hj
    rw [mul_left_comm, hj, mul_comm (eval p (pderiv j B)), mul_left_comm (v j)]
  rw [htB, mul_zero] at heq
  exact mul_ne_zero hi htR heq

private theorem nonbase {F : Polynomial} {ξ p : Point}
    (hξ : ∃ A, Lifts F 4 A ξ) (hp : ¬ IsBasePoint (pairing F) 3 4 p) :
    ∃ A, Lifts F 4 A ξ ∧ eval p A ≠ 0 := by
  obtain ⟨A, ha⟩ := hξ
  by_cases hn : eval p A = 0
  · unfold IsBasePoint at hp
    push_neg at hp
    obtain ⟨B, hb, he, hne⟩ := hp
    refine ⟨A + B, ha.add_apolar ⟨hb, ?_⟩, ?_⟩
    · intro D hd
      rw [mul_comm]
      exact he D hd
    · rw [map_add, hn, zero_add]
      exact hne
  exact ⟨A, ha, hn⟩

private theorem joint {F : Polynomial} {ξ : Point}
    (hξ : ∃ A, Lifts F 4 A ξ) (hne : ¬ IsBasePoint (pairing F) 3 4 ξ)
    (u : Finset Point) (hu : ∀ p ∈ u, p ≠ 0)
    (hr : ∀ p : Point, p ≠ 0 → IsBasePoint (pairing F) 3 4 p →
      ∃ A, Lifts F 4 A ξ ∧ Repairs F ξ p A) :
    ∃ A, Lifts F 4 A ξ ∧ eval ξ A ≠ 0 ∧ ∀ p ∈ u, Repairs F ξ p A := by
  have ht (p : u) : ∃ L : Polynomial →ₗ[ℂ] ℂ, (∃ A, Lifts F 4 A ξ ∧ L A ≠ 0) ∧
      ∀ A, L A ≠ 0 → Repairs F ξ p.val A := by
    by_cases hp : IsBasePoint (pairing F) 3 4 p.val
    · obtain ⟨A, ha, h⟩ := hr p.val (hu _ p.property) hp
      rcases h with h | ⟨B, hb, hz, i, j, h⟩
      · exact ⟨(aeval (R := ℂ) p.val).toLinearMap, ⟨A, ha, h⟩, fun _ hn => Or.inl hn⟩
      · exact ⟨minor p.val i j B, ⟨A, ha, h⟩, fun _ hn => Or.inr ⟨B, hb, hz, i, j, hn⟩⟩
    exact ⟨(aeval (R := ℂ) p.val).toLinearMap, nonbase hξ hp, fun _ hn => Or.inl hn⟩
  choose L hl hgood using ht
  let T : (Unit ⊕ ↥u) → Polynomial →ₗ[ℂ] ℂ :=
    Sum.elim (fun _ => (aeval (R := ℂ) ξ).toLinearMap) L
  have he : ∀ k, ∃ A, Lifts F 4 A ξ ∧ T k A ≠ 0 := by
    rintro (_ | p)
    · exact nonbase hξ hne
    · exact hl p
  obtain ⟨A, ha, harr⟩ := lift_choice T hξ he
  exact ⟨A, ha, harr (.inl ()), fun p hp => hgood ⟨p, hp⟩ A (harr (.inr ⟨p, hp⟩))⟩

end OnePower

open OnePower

/-- A quartic lift at ξ may simultaneously remove new base points and
make the surviving old points simple. The sole cost is the power at ξ. -/
theorem rankLE_of_quartic_shift {F Q R : Polynomial} {ξ : Point} (hF : Septic F)
    (hξ : ∀ D, Apolar F 3 D → eval ξ D = 0)
    (hne : ¬ IsBasePoint (pairing F) 3 4 ξ)
    (hQ : Apolar F 3 Q) (hq : Q ≠ 0) (hR : Apolar F 4 R) (hn : R ≠ 0)
    (hz : eval ξ R = 0) (hc : IsRelPrime Q R)
    (hr : ∀ p : Point, p ≠ 0 → IsBasePoint (pairing F) 3 4 p →
      ∃ A, Lifts F 4 A ξ ∧ Repairs F ξ p A) :
    RankLE F 17 := by
  obtain ⟨u, hu, hcover⟩ := finite_projective_intersection hQ.1 hR.1 hq hn hc
  have hξ' := lift_of_vanishing (F := F) (b := 4) (by decide) ξ hξ
  obtain ⟨A, ha, he, hgood⟩ := OnePower.joint hξ' hne u (fun p hp => (hu p hp).1) hr
  let G := F - C (eval ξ A)⁻¹ * linearForm ξ ^ 7
  have hG : Septic G := IsHomogeneous.sub hF (IsHomogeneous.C_mul (seventh_power_septic ξ) _)
  have hag : Apolar G 4 A := ha.remove (by decide) he
  have hqg : Apolar G 3 Q := hQ.remove (by decide) (hξ Q hQ) _
  have hrg : Apolar G 4 R := hR.remove (by decide) hz _
  apply rankLE_restore (s := 16) (p := ξ) (c := (eval ξ A)⁻¹)
  apply rankLE_of_simple_quartic_base hG
  intro p hp hb
  have hvan (V : Polynomial) (hv : Apolar G 4 V) : eval p V = 0 := by
    apply hb _ hv.1
    intro D hd
    rw [mul_comm]
    exact hv.2 D hd
  have hpq : eval p Q = 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hp
    have hqk : Apolar G 4 (Q * X k) := by
      refine ⟨hqg.1.mul (isHomogeneous_X ℂ k), ?_⟩
      intro D hd
      rw [mul_assoc]
      exact hqg.2 _ ((isHomogeneous_X ℂ k).mul hd)
    have hk' := hvan _ hqk
    rw [map_mul, eval_X] at hk'
    exact (mul_eq_zero.mp hk').resolve_right hk
  obtain ⟨x, hx, c, hcz, rfl⟩ := hcover p hp hpq (hvan R hrg)
  rcases hgood x hx with hn' | ⟨B, hb', hz', i, j, htest⟩
  · have hp' := hvan A hag
    rw [eval_smul_of_homogeneous ha.1] at hp'
    exact (mul_ne_zero (pow_ne_zero _ hcz) hn' hp').elim
  refine ⟨B, A, hb'.remove (by decide) hz' _, hag, i, j, ?_⟩
  have hd := ((homogeneous_pderiv (by decide : 1 ≤ 4) hb'.1 i).mul
    (homogeneous_pderiv (by decide : 1 ≤ 4) ha.1 j)).sub
      ((homogeneous_pderiv (by decide : 1 ≤ 4) hb'.1 j).mul
        (homogeneous_pderiv (by decide : 1 ≤ 4) ha.1 i))
  rw [eval_smul_of_homogeneous hd]
  exact mul_ne_zero (pow_ne_zero _ hcz) htest

end TernarySeptic
end
