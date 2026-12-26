import TernarySeptic.TripleNormal
import TernarySeptic.Triple
import TernarySeptic.InteriorSmooth
import TernarySeptic.EightInterior

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

noncomputable section
namespace TernarySeptic.Triple

open MvPolynomial Double OnePower

private theorem tangent_product (p v : Point) (A B : Polynomial) :
    tangentEval p v (A * B) =
      tangentEval p v A * eval p B + eval p A * tangentEval p v B := by
  change (∑ i, v i * eval p (pderiv i (A * B))) =
    (∑ i, v i * eval p (pderiv i A)) * eval p B +
      eval p A * ∑ i, v i * eval p (pderiv i B)
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_mul, map_add, map_mul, map_mul]
  ring

private theorem line_vanishes {F P S T : Polynomial} {p v : Point}
    (hn : p ≠ 0) (hv : ∀ c : ℂ, v ≠ c • p)
    (hS : S.IsHomogeneous 1) (hT : T.IsHomogeneous 1)
    (he : Lifts F 3 (P * P * S) p)
    (ht : ∀ A : Polynomial, A.IsHomogeneous 4 →
      pairing F (P * P * T * A) = tangentEval p v A) :
    eval p S = 0 := by
  by_contra h
  apply (show ¬∃ c : ℂ, v = c • p from fun ⟨c, hc⟩ => hv c hc)
  apply Interior.radial hn
  intro M hm hz
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hn
  change p k ≠ 0 at hk
  have t := ht _ (hS.mul (hm.mul (isHomogeneous_X_pow k 2)))
  rw [show P * P * T * (S * (M * X k ^ 2)) = P * P * S * (T * (M * X k ^ 2)) by ring,
    he.2 _ (hT.mul (hm.mul (isHomogeneous_X_pow k 2))), tangent_product,
    Interior.tangent_mul hz, map_mul, map_mul, hz, zero_mul, mul_zero, mul_zero, zero_add,
    map_pow, eval_X] at t
  exact (mul_eq_zero.mp ((mul_eq_zero.mp t.symm).resolve_left h)).resolve_right
    (pow_ne_zero _ hk)

private theorem transverse_line {F P S T : Polynomial} {p v : Point}
    (hP : P.IsHomogeneous 1) (hp : Prime P) (hq : Apolar F 3 (P * P * P))
    (hn : p ≠ 0) (hz : eval p P = 0) (hv : ∀ c : ℂ, v ≠ c • p)
    (hS : S.IsHomogeneous 1) (hT : T.IsHomogeneous 1)
    (hs : eval p S = 0) (hnd : ¬P ∣ S)
    (ht : ∀ A : Polynomial, A.IsHomogeneous 4 →
      pairing F (P * P * T * A) = tangentEval p v A) :
    tangentEval p v P = 0 ∧ tangentEval p v S ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hn
  change p k ≠ 0 at hk
  have h : tangentEval p v P = 0 := by
    have t := ht _ (hP.mul (isHomogeneous_X_pow k 3))
    rw [show P * P * T * (P * X k ^ 3) = P * P * P * (T * X k ^ 3) by ring,
      hq.2 _ (hT.mul (isHomogeneous_X_pow k 3)), Interior.tangent_mul hz,
      map_pow, eval_X] at t
    exact (mul_eq_zero.mp t.symm).resolve_right (pow_ne_zero _ hk)
  refine ⟨h, ?_⟩
  intro h'
  apply (show ¬∃ c : ℂ, v = c • p from fun ⟨c, hc⟩ => hv c hc)
  apply Interior.radial hn
  intro M hm hmz
  obtain ⟨A, B, _, _, hM⟩ := ray (d := 1) (Or.inr (Or.inr rfl))
    hn hP hp hz hS hs hnd (hm.mul (isHomogeneous_X ℂ k)) (by rw [map_mul, hmz, zero_mul])
  have e := congrArg (tangentEval p v) hM
  rw [map_add, Interior.tangent_mul hmz, Interior.tangent_mul hz, Interior.tangent_mul hs,
    h, h', zero_mul, zero_mul, add_zero, eval_X] at e
  exact (mul_eq_zero.mp e).resolve_right hk

private theorem unique_base {F P S : Polynomial} {p : Point}
    (hr : middleRank F = 9) (hP : P.IsHomogeneous 1) (hp : Prime P)
    (hq : Apolar F 3 (P * P * P)) (hw : Wide F P)
    (hn : p ≠ 0) (hz : eval p P = 0)
    (hS : S.IsHomogeneous 1) (hs : eval p S = 0) (hnd : ¬P ∣ S)
    (he : Lifts F 3 (P * P * S) p) :
    ∀ x : Point, x ≠ 0 → IsBasePoint (pairing F) 3 4 x →
      ∃ c : ℂ, c ≠ 0 ∧ x = c • p := by
  have hu : Apolar F 4 (P * P * (S * S)) := by
    rw [← mul_assoc]
    exact lift_kills he hS hs
  have hall := double_factor hr hp hq hw hu (fun h => (hp.dvd_or_dvd h).elim hnd hnd)
  intro x hx hb
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  change x k ≠ 0 at hk
  have hxP : eval x P = 0 := by
    have h := hb _ (hq.1.mul hP) (by
      intro D hd
      rw [mul_comm D, mul_assoc]
      exact hq.2 _ (hP.mul hd))
    rw [map_mul, map_mul, map_mul] at h
    by_contra e
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero e e) e) e h
  obtain ⟨E, hE⟩ : ∃ E, Lifts F 3 E x := (lift_iff (pairing F) 3 4 x).mpr hb
  have hd := hall _ (lift_kills hE hP hxP) (dvd_mul_left _ _)
  rw [mul_comm E] at hd
  obtain ⟨T, hT, rfl⟩ := pure_lift hr hP hp hq hw hxP hE (cancel hp hd)
  have hxS : eval x S = 0 := by
    have e := hE.2 _ ((hS.mul hS).mul (isHomogeneous_X_pow k 2))
    rw [show P * P * T * (S * S * X k ^ 2) = P * P * (S * S) * (T * X k ^ 2) by ring,
      hu.2 _ (hT.mul (isHomogeneous_X_pow k 2)), map_mul, map_mul, map_pow, eval_X] at e
    by_contra h
    exact mul_ne_zero (mul_ne_zero h h) (pow_ne_zero _ hk) e.symm
  have hx' : ∃ c : ℂ, x = c • p := by
    apply Interior.on_ray hn
    intro M hm hmz
    obtain ⟨A, B, _, _, hM⟩ := ray (d := 1) (Or.inr (Or.inr rfl))
      hn hP hp hz hS hs hnd (hm.mul (isHomogeneous_X ℂ k)) (by rw [map_mul, hmz, zero_mul])
    have e := congrArg (eval x) hM
    rw [map_add, map_mul, map_mul, map_mul, hxP, hxS, zero_mul, zero_mul, add_zero, eval_X] at e
    exact (mul_eq_zero.mp e).resolve_right hk
  obtain ⟨c, hc⟩ := hx'
  exact ⟨c, fun e => hx (hc.trans (by rw [e, zero_smul])), hc⟩

private theorem double_contact {F P S T q : Polynomial} {p v : Point}
    (hP : P.IsHomogeneous 1) (hp : Prime P) (hn : p ≠ 0) (hz : eval p P = 0)
    (hS : S.IsHomogeneous 1) (hs : eval p S = 0) (hnd : ¬P ∣ S)
    (hT : T.IsHomogeneous 1)
    (he : Lifts F 3 (P * P * S) p)
    (ht : ∀ A : Polynomial, A.IsHomogeneous 4 →
      pairing F (P * P * T * A) = tangentEval p v A)
    (htr : tangentEval p v P = 0 ∧ tangentEval p v S ≠ 0) (hq : Apolar F 4 q) :
    ∃ U V : Polynomial, U.IsHomogeneous 3 ∧ V.IsHomogeneous 2 ∧ q = P * U + S^2 * V := by
  have hqz : eval p q = 0 := by
    rw [← he.2 q hq.1, mul_comm, hq.2 _ he.1]
  have hqt : tangentEval p v q = 0 := by
    rw [← ht q hq.1, mul_comm, hq.2 _ ((hP.mul hP).mul hT)]
  obtain ⟨A, B, ha, hb, rfl⟩ := ray (d := 3) (Or.inr (Or.inl rfl))
    hn hP hp hz hS hs hnd hq.1 hqz
  rw [map_add, Interior.tangent_mul hz, Interior.tangent_mul hs, htr.1, zero_mul, zero_add] at hqt
  obtain ⟨C', D, hc, hd, rfl⟩ := ray (d := 2) (Or.inl rfl)
    hn hP hp hz hS hs hnd hb ((mul_eq_zero.mp hqt).resolve_left htr.2)
  exact ⟨A + S * C', D, ha.add (hS.mul hc), hd, by ring⟩

private theorem triple_contact {F P S : Polynomial} {p : Point}
    (hP : P.IsHomogeneous 1) (hp : Prime P) (hn : p ≠ 0) (hz : eval p P = 0)
    (hS : S.IsHomogeneous 1) (hs : eval p S = 0) (hnd : ¬P ∣ S)
    (hw : Wide F P)
    (h2 : ∀ q, Apolar F 4 q →
      ∃ U V : Polynomial, U.IsHomogeneous 3 ∧ V.IsHomogeneous 2 ∧ q = P * U + S^2 * V) :
    ∃ U N : Polynomial, U.IsHomogeneous 3 ∧ N.IsHomogeneous 1 ∧
      Apolar F 4 (P * U + S ^ 3 * N) ∧ ¬P ∣ N := by
  have hex : ∃ A B : Polynomial, A.IsHomogeneous 3 ∧ B.IsHomogeneous 2 ∧
      Apolar F 4 (P * A + S ^ 2 * B) ∧ (¬P ∣ P * A + S ^ 2 * B) ∧ eval p B = 0 := by
    obtain ⟨q, hq, hc⟩ := exists_coprime_apolar F hp.ne_zero 4 (by decide)
    have hq' : ¬P ∣ q := fun h => hp.not_unit (hc (dvd_refl _) h)
    obtain ⟨A, B, ha, hb, rfl⟩ := h2 q hq
    by_cases he : eval p B = 0
    · exact ⟨A, B, ha, hb, hq, hq', he⟩
    obtain ⟨r, hr, hh⟩ := hw _ hq hq'
    obtain ⟨D, E, hd, hE, rfl⟩ := h2 r hr
    let c := -eval p E / eval p B
    have hg := hr.pencil hq c
    have hh' := hh c
    have e : P * D + S ^ 2 * E + C c * (P * A + S ^ 2 * B) =
        P * (D + C c * A) + S ^ 2 * (E + C c * B) := by ring
    rw [e] at hg hh'
    refine ⟨_, _, hd.add (ha.C_mul c), hE.add (hb.C_mul c), hg, hh', ?_⟩
    rw [map_add, map_mul, eval_C, show c = -eval p E / eval p B from rfl,
      div_mul_cancel₀ _ he, add_neg_cancel]
  obtain ⟨A, B, ha, hb, hg, hh, he⟩ := hex
  obtain ⟨D, N, hd, hn', rfl⟩ := ray (d := 1) (Or.inr (Or.inr rfl))
    hn hP hp hz hS hs hnd hb he
  have e : P * A + S ^ 2 * (P * D + S * N) = P * (A + S ^ 2 * D) + S ^ 3 * N := by ring
  rw [e] at hg hh
  exact ⟨_, N, ha.add ((hS.pow 2).mul hd), hn', hg,
    fun h => hh (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right h _))⟩

open UniqueFactorizationMonoid

/-- A tangent polar gives a unique quartic base. A reduced member meets
the repeated line at that base with contact at least three and a nonzero
normal derivative. -/
theorem section_exists {F P S T : Polynomial} {p v : Point}
    (hr : middleRank F = 9) (hP : P.IsHomogeneous 1) (hp : Prime P)
    (hq : Apolar F 3 (P * P * P)) (hw : Wide F P) (hn : p ≠ 0)
    (hz : eval p P = 0) (hv : ∀ c : ℂ, v ≠ c • p)
    (hS : S.IsHomogeneous 1) (hT : T.IsHomogeneous 1)
    (he : Lifts F 3 (P * P * S) p)
    (ht : ∀ A : Polynomial, A.IsHomogeneous 4 →
      pairing F (P * P * T * A) = tangentEval p v A) :
    eval p S = 0 ∧ (¬ P ∣ S) ∧
      (∀ x : Point, x ≠ 0 → IsBasePoint (pairing F) 3 4 x → ∃ c : ℂ, c ≠ 0 ∧ x = c • p) ∧
      ∃ U N : Polynomial, U.IsHomogeneous 3 ∧ N.IsHomogeneous 1 ∧ eval p U ≠ 0 ∧
        Apolar F 4 (P * U + S ^ 3 * N) ∧ Squarefree (P * U + S ^ 3 * N) := by
  have hs := line_vanishes hn hv hS hT he ht
  have hnd := lift_not_triple hP hq hn hS he
  refine ⟨hs, hnd, unique_base hr hP hp hq hw hn hz hS hs hnd he, ?_⟩
  have htr := transverse_line hP hp hq hn hz hv hS hT hs hnd ht
  obtain ⟨U, N, hu, hN, ha, hno⟩ := triple_contact hP hp hn hz hS hs hnd hw
    (fun _ h => double_contact hP hp hn hz hS hs hnd hT he ht htr h)
  have hU := normal_coeff hr hP hp hq hw hn hz hS hs hnd he hu hN ha hno
  let q := P * U + S ^ 3 * N
  have hd : ¬ P ∣ q := by
    intro h
    have h' := (dvd_add_right (dvd_mul_right P U)).mp h
    exact hnd (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd h').resolve_right hno))
  have hc : IsRelPrime P q := by
    apply (isRelPrime_iff_no_prime_factors hp.ne_zero).mpr
    intro D hD hdq hprime
    exact hd ((hprime.irreducible.dvd_symm hp.irreducible hD).trans hdq)
  have hc' : IsRelPrime (P ^ 4) q := hc.pow_left
  have hnq : q ≠ 0 := fun e => hd (by simp [e])
  have hi : ∀ c : ℂ, P ^ 4 ≠ C c * q := by
    intro c h
    have hunit : IsUnit q := hc' ⟨C c, h.trans (mul_comm _ _)⟩ (dvd_refl q)
    have hdeg := (isUnit_iff_totalDegree_of_isReduced.mp hunit).2
    change (P * U + S ^ 3 * N).totalDegree = 0 at hdeg
    rw [ha.1.totalDegree hnq] at hdeg
    exact (by decide : (4 : ℕ) ≠ 0) hdeg
  obtain ⟨i, hwr⟩ := exists_wronskian hnq hi
  have hbad := pencil_squarefree hwr (fun D hdq hdP =>
    hc' ((dvd_mul_right D D).trans hdP) ((dvd_mul_right D D).trans hdq))
  obtain ⟨t, ht'⟩ := hbad.exists_notMem
  have h4 : Apolar F 4 (P ^ 4) := by
    rw [show P ^ 4 = P * P * P * P by ring]
    refine ⟨hq.1.mul hP, ?_⟩
    intro D hD
    rw [mul_assoc]
    exact hq.2 _ (hP.mul hD)
  have hsq : Squarefree (q + C t * P ^ 4) := Classical.byContradiction ht'
  have hq' : Apolar F 4 (q + C t * P ^ 4) := ha.pencil h4 t
  have e : q + C t * P ^ 4 = P * (U + C t * P ^ 3) + S ^ 3 * N := by
    unfold q
    ring
  rw [e] at hsq hq'
  refine ⟨_, N, hu.add ((hP.pow 3).C_mul t), hN, ?_, hq', hsq⟩
  rw [map_add, map_mul, map_pow, hz, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, add_zero]
  exact hU

end TernarySeptic.Triple
end
