import TernarySeptic.Transpose

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option warningAsError true

noncomputable section

namespace TernarySeptic

open MvPolynomial Module

/-- Vanishing of every apolar test of degree b at a representative p. -/
def IsBasePoint (f : Polynomial →ₗ[ℂ] ℂ) (k b : ℕ) (p : Fin 3 → ℂ) : Prop :=
  ∀ H : Polynomial, H.IsHomogeneous b →
    (∀ D : Polynomial, D.IsHomogeneous k → f (D * H) = 0) → eval p H = 0

namespace BaseInterpolation

abbrev Pt := Fin 3 → ℂ

def Separated (S : Set Pt) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
    ∃ L : Polynomial, L.IsHomogeneous 1 ∧ eval p L ≠ 0 ∧ eval q L = 0

theorem Separated.mono {S T : Set Pt} (h : Separated S) (sub : T ⊆ S) :
    Separated T :=
  fun p hp q hq => h p (sub hp) q (sub hq)

def ev (k : ℕ) (p : Pt) : Forms k →ₗ[ℂ] ℂ where
  toFun D := eval p D.val
  map_add' D E := map_add (eval p) D.val E.val
  map_smul' c D := by
    change eval p (c • D.val) = c * eval p D.val
    rw [MvPolynomial.smul_eq_C_mul, map_mul, eval_C]

def restriction (k : ℕ) (u : Finset Pt) : Forms k →ₗ[ℂ] (u → ℂ) :=
  LinearMap.pi fun p : u => ev k p.val

def Interpolates (k : ℕ) (u : Finset Pt) : Prop :=
  ∀ g : Pt → ℂ, ∃ H : Polynomial, H.IsHomogeneous k ∧ ∀ p ∈ u, eval p H = g p

theorem Interpolates.dimension {k : ℕ} {u : Finset Pt} (h : Interpolates k u) :
    u.card + finrank ℂ (LinearMap.ker (restriction k u)) = finrank ℂ (Forms k) := by
  classical
  have hs : Function.Surjective (restriction k u) := by
    intro g
    obtain ⟨H, hH, he⟩ := h (fun p => if hp : p ∈ u then g ⟨p, hp⟩ else 0)
    refine ⟨⟨H, hH⟩, ?_⟩
    funext p
    change eval p.val H = g p
    simpa only [dif_pos p.property] using he p.val p.property
  have hdim := (restriction k u).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_fintype_fun_eq_card,
    Fintype.card_coe] at hdim
  exact hdim

/-- One new point costs at most one more degree. A single linear form
vanishes there and is nonzero on the entire old interpolation set. -/
private theorem grow {S : Set Pt} (hi : S.Infinite) (hs : Separated S)
    {k : ℕ} {u : Finset Pt} (hu : ↑u ⊆ S) (ht : Interpolates k u) :
    ∃ v : Finset Pt, ↑v ⊆ S ∧ v.card = u.card + 1 ∧ Interpolates (k + 1) v := by
  classical
  obtain ⟨x, hx, hxu⟩ := hi.exists_notMem_finset u
  let W := LinearMap.ker (ev 1 x)
  let tests (p : u) : Dual ℂ W := (ev 1 p.val).comp W.subtype
  have htests : ∀ p : u, ∃ L : W, tests p L ≠ 0 := by
    intro p
    obtain ⟨L, hL, hp, hz⟩ := hs p.val (hu p.property) x hx
      (fun e => hxu (e ▸ p.property))
    exact ⟨⟨⟨L, hL⟩, LinearMap.mem_ker.mpr hz⟩, hp⟩
  obtain ⟨l, hl⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (K := ℂ) (M := ↥W) (ι := ↥u) tests htests
  let L := l.val.val
  have hL : L.IsHomogeneous 1 := l.val.property
  have hLx : eval x L = 0 := l.property
  obtain ⟨y, hy, hxy⟩ := hi.exists_notMem_finset {x}
  obtain ⟨A, hA, hAx, _⟩ := hs x hx y hy (Ne.symm (by simpa using hxy))
  refine ⟨insert x u, ?_, Finset.card_insert_of_notMem hxu, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact hx
    · exact hu h
  intro g
  let R := C (g x / eval x A ^ (k + 1)) * A ^ (k + 1)
  have hR : R.IsHomogeneous (k + 1) := by
    simpa only [one_mul] using (hA.pow (k + 1)).C_mul (g x / eval x A ^ (k + 1))
  obtain ⟨H, hH, hh⟩ := ht (fun p => (g p - eval p R) / eval p L)
  refine ⟨R + H * L, hR.add (hH.mul hL), ?_⟩
  intro p hp
  rw [map_add, map_mul (eval p) H L]
  rcases Finset.mem_insert.mp hp with rfl | h
  · rw [hLx, mul_zero, add_zero]
    unfold R
    rw [map_mul, eval_C, map_pow, div_mul_cancel₀ _ (pow_ne_zero _ hAx)]
  · have hn : eval p L ≠ 0 := hl ⟨p, h⟩
    rw [hh p h, div_mul_cancel₀ _ hn]
    ring

theorem ordinary {S : Set Pt} (hi : S.Infinite) (hs : Separated S) (k : ℕ) :
    ∃ u : Finset Pt, ↑u ⊆ S ∧ u.card = k + 1 ∧ Interpolates k u := by
  classical
  induction k with
  | zero =>
    obtain ⟨x, hx⟩ := hi.nonempty
    refine ⟨{x}, by simpa using hx, Finset.card_singleton x, ?_⟩
    intro g
    exact ⟨C (g x), isHomogeneous_C _ _, by simp⟩
  | succ k ih =>
    obtain ⟨u, hu, hcard, ht⟩ := ih
    obtain ⟨v, hv, hc, hv'⟩ := grow hi hs hu ht
    exact ⟨v, hv, by omega, hv'⟩

/-- In the absence of an infinite collinear subset start with three
independent linear evaluations instead of two. -/
private theorem extra {S : Set Pt} (hi : S.Infinite) (hs : Separated S)
    (hn : ∀ L : Polynomial, L.IsHomogeneous 1 → L ≠ 0 → {p ∈ S | eval p L = 0}.Finite)
    (k : ℕ) :
    ∃ u : Finset Pt, ↑u ⊆ S ∧ u.card = k + 3 ∧ Interpolates (k + 1) u := by
  classical
  induction k with
  | zero =>
    obtain ⟨u, hu, hc, ht⟩ := ordinary hi hs 1
    have hdim := ht.dimension
    rw [finrank_forms, hc] at hdim
    have hpos : 0 < finrank ℂ (LinearMap.ker (restriction 1 u)) := by
      norm_num [Nat.choose] at hdim
      omega
    haveI : Nontrivial (LinearMap.ker (restriction 1 u)) :=
      Module.nontrivial_of_finrank_pos (R := ℂ) hpos
    obtain ⟨w, hw⟩ := exists_ne (0 : LinearMap.ker (restriction 1 u))
    let l := w.val
    have hl : l ∈ LinearMap.ker (restriction 1 u) := w.property
    have hl0 : l ≠ 0 := fun e => hw (Subtype.ext e)
    have hlz : ∀ p ∈ u, eval p l.val = 0 :=
      fun p hp => congrFun (LinearMap.mem_ker.mp hl) (⟨p, hp⟩ : u)
    obtain ⟨x, hx, hnx⟩ := hi.exists_notMem_finite
      (hn l.val l.property (fun he => hl0 (Subtype.ext he)))
    have hxL : eval x l.val ≠ 0 := fun h => hnx ⟨hx, h⟩
    have hxu : x ∉ u := fun h => hxL (hlz x h)
    refine ⟨insert x u, ?_, by rw [Finset.card_insert_of_notMem hxu, hc], ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | h
      · exact hx
      · exact hu h
    intro g
    obtain ⟨H, hH, hh⟩ := ht g
    have hL : l.val.IsHomogeneous 1 := l.property
    refine ⟨H + C ((g x - eval x H) / eval x l.val) * l.val,
      hH.add (hL.C_mul _), ?_⟩
    intro p hp
    rw [map_add, map_mul, eval_C]
    rcases Finset.mem_insert.mp hp with rfl | h
    · rw [div_mul_cancel₀ _ hxL]
      ring
    · rw [hlz p h, mul_zero, add_zero, hh p h]
  | succ k ih =>
    obtain ⟨u, hu, hcard, ht⟩ := ih
    obtain ⟨v, hv, hc, hv'⟩ := grow hi hs hu ht
    exact ⟨v, hv, by omega, hv'⟩

/-- Comparing the two orders of multiplication forces every lift of q
to vanish at any distinct base point p. -/
private theorem cross {f : Polynomial →ₗ[ℂ] ℂ} {k b : ℕ} (hkb : k < b)
    {p q : Pt} (hp : IsBasePoint f k b p)
    (hsep : ∃ L : Polynomial, L.IsHomogeneous 1 ∧ eval p L ≠ 0 ∧ eval q L = 0)
    {D : Polynomial} (hD : D.IsHomogeneous k)
    (h : ∀ H : Polynomial, H.IsHomogeneous b → f (D * H) = eval q H) :
    eval p D = 0 := by
  obtain ⟨E, hE, he⟩ := (lift_iff f k b p).mpr hp
  obtain ⟨L, hL, hlp, hlq⟩ := hsep
  have hm (A : Polynomial) (ha : A.IsHomogeneous k) :
      (A * L ^ (b - k)).IsHomogeneous b := by
    simpa only [one_mul, Nat.add_sub_of_le hkb.le] using ha.mul (hL.pow (b - k))
  have hz := he _ (hm D hD)
  rw [mul_left_comm, h _ (hm E hE), map_mul, map_pow, hlq,
    zero_pow (Nat.sub_pos_of_lt hkb).ne', mul_zero, map_mul, map_pow] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_right (pow_ne_zero _ hlp)

/-- The lifts at v lie in the kernel of restriction to u. Testing them
against interpolants at v bounds the dimension of that kernel below. -/
private theorem budget {S : Set Pt} (hs : Separated S)
    {f : Polynomial →ₗ[ℂ] ℂ} {k b : ℕ} (hkb : k < b)
    (hb : ∀ p ∈ S, IsBasePoint f k b p)
    {u v : Finset Pt} (hu : ↑u ⊆ S) (hv : ↑v ⊆ S \ ↑u)
    (hi : Interpolates k u) (hj : Interpolates b v) :
    u.card + v.card ≤ finrank ℂ (Forms k) := by
  let W := LinearMap.ker (restriction k u)
  let A : Forms b →ₗ[ℂ] Dual ℂ W := ((contraction f k b).comp W.subtype).flip
  have hker : LinearMap.ker A ≤ LinearMap.ker (restriction b v) := by
    intro H hH
    apply LinearMap.mem_ker.mpr
    funext q
    obtain ⟨hq, hnq⟩ := hv q.property
    obtain ⟨D, hD, hd⟩ := (lift_iff f k b q.val).mpr (hb q.val hq)
    have hm : (⟨D, hD⟩ : Forms k) ∈ W := by
      apply LinearMap.mem_ker.mpr
      funext p
      have hp := hu p.property
      exact cross hkb (hb _ hp)
        (hs _ hp _ hq (fun e => hnq (e ▸ (show p.val ∈ (↑u : Set Pt) from p.property))))
        hD hd
    change eval q.val H.val = 0
    rw [← hd H.val H.property]
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hH) (⟨⟨D, hD⟩, hm⟩ : W)
  have hl := Submodule.finrank_mono hker
  have hr : finrank ℂ (LinearMap.range A) ≤ finrank ℂ (LinearMap.ker (restriction k u)) :=
    (LinearMap.range A).finrank_le.trans_eq
      (Subspace.dual_finrank_eq (K := ℂ) (V := ↥W))
  have ha := A.finrank_range_add_finrank_ker
  have h₁ := hi.dimension
  have h₂ := hj.dimension
  omega

private theorem small {f : Polynomial →ₗ[ℂ] ℂ} {k b : ℕ} (hk : k ≤ 2) (hb : 4 ≤ b)
    {S : Set Pt} (hi : S.Infinite) (hs : Separated S)
    (hp : ∀ p ∈ S, IsBasePoint f k b p) : False := by
  obtain ⟨u, hu, hc, ht⟩ := ordinary hi hs k
  obtain ⟨v, hv, hd, ht'⟩ := ordinary (hi.diff u.finite_toSet)
    (hs.mono Set.diff_subset) b
  have h := budget hs (by omega : k < b) hp hu hv ht ht'
  rw [finrank_forms] at h
  interval_cases k <;> norm_num [Nat.choose] at h <;> omega

private def timesLine (L : Polynomial) (hL : L.IsHomogeneous 1) : Forms 2 →ₗ[ℂ] Forms 3 where
  toFun D := ⟨D.val * L, IsHomogeneous.mul D.property hL⟩
  map_add' D E := Subtype.ext (add_mul D.val E.val L)
  map_smul' c D := Subtype.ext (smul_mul_assoc c D.val L)

/-- On a line, four independent cubic evaluations have a six dimensional
kernel. Multiples of the line already give all six dimensions. -/
private theorem on_line {f : Polynomial →ₗ[ℂ] ℂ} {b : ℕ} (hb : 4 ≤ b)
    {S : Set Pt} (hi : S.Infinite) (hs : Separated S)
    (hp : ∀ p ∈ S, IsBasePoint f 3 b p)
    {L : Polynomial} (hL : L.IsHomogeneous 1) (hL0 : L ≠ 0)
    (hz : ∀ p ∈ S, eval p L = 0) : False := by
  obtain ⟨u, hu, hc, ht⟩ := ordinary hi hs 3
  let M := timesLine L hL
  have hm : Function.Injective M := by
    intro D E he
    exact Subtype.ext (mul_right_cancel₀ hL0 (congrArg Subtype.val he))
  have heq : LinearMap.range M = LinearMap.ker (restriction 3 u) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨D, rfl⟩
      apply LinearMap.mem_ker.mpr
      funext p
      change eval p.val (D.val * L) = 0
      rw [map_mul, hz p.val (hu p.property), mul_zero]
    · have hdim := ht.dimension
      rw [hc, finrank_forms] at hdim
      rw [LinearMap.finrank_range_of_inj hm, finrank_forms]
      norm_num [Nat.choose] at hdim ⊢
      omega
  let g : Polynomial →ₗ[ℂ] ℂ := f.comp (LinearMap.mul ℂ Polynomial L)
  apply small (f := g) (by decide : 2 ≤ 2) hb (hi.diff u.finite_toSet)
    (hs.mono Set.diff_subset)
  intro q hq
  obtain ⟨D, hD, hd⟩ := (lift_iff f 3 b q).mpr (hp q hq.1)
  have hmem : (⟨D, hD⟩ : Forms 3) ∈ LinearMap.range M := by
    rw [heq]
    apply LinearMap.mem_ker.mpr
    funext p
    have h := hu p.property
    exact cross (by omega : 3 < b) (hp _ h)
      (hs _ h q hq.1 (fun e => hq.2 (e ▸ (show p.val ∈ (↑u : Set Pt) from p.property)))) hD hd
  obtain ⟨E, he⟩ := hmem
  have hed : E.val * L = D := congrArg Subtype.val he
  apply (lift_iff g 2 b q).mp
  refine ⟨E.val, E.property, ?_⟩
  intro H hH
  change f (L * (E.val * H)) = eval q H
  rw [← mul_assoc, mul_comm L, hed, hd _ hH]

end BaseInterpolation

open BaseInterpolation

/-- Finiteness for all complementary degrees of a septic above the middle.
Each representative is separated from every other by a linear test. -/
theorem finite_base_locus (f : Polynomial →ₗ[ℂ] ℂ) (k b : ℕ)
    (hk : k ≤ 3) (hb : 4 ≤ b) (S : Set (Fin 3 → ℂ))
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      ∃ L : Polynomial, L.IsHomogeneous 1 ∧ eval p L ≠ 0 ∧ eval q L = 0)
    (hbase : ∀ p ∈ S, IsBasePoint f k b p) : S.Finite := by
  by_contra hi
  change S.Infinite at hi
  have hs : Separated S := hsep
  by_cases h : k ≤ 2
  · exact small h hb hi hs hbase
  have hk3 : k = 3 := by omega
  subst k
  have hn : ∀ L : Polynomial, L.IsHomogeneous 1 → L ≠ 0 → {p ∈ S | eval p L = 0}.Finite := by
    intro L hL hl
    by_contra hline
    exact on_line hb hline (hs.mono (fun _ hp => hp.1)) (fun p hp => hbase p hp.1)
      hL hl (fun _ hp => hp.2)
  obtain ⟨u, hu, hc, ht⟩ := extra hi hs hn 2
  have hn' : ∀ L : Polynomial, L.IsHomogeneous 1 → L ≠ 0 →
      {p ∈ S \ ↑u | eval p L = 0}.Finite :=
    fun L hL h₀ => (hn L hL h₀).subset (fun _ hp => ⟨hp.1.1, hp.2⟩)
  obtain ⟨v, hv, hd, hv'⟩ := extra (hi.diff u.finite_toSet) (hs.mono Set.diff_subset) hn' (b - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at hv'
  have hbudget := budget hs (by omega : 3 < b) hbase hu hv ht hv'
  rw [finrank_forms] at hbudget
  norm_num [Nat.choose] at hbudget
  omega

theorem eval_smul_of_homogeneous {k : ℕ} {D : Polynomial} (hD : D.IsHomogeneous k)
    (p : Fin 3 → ℂ) (c : ℂ) : eval (c • p) D = c ^ k * eval p D := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hd : m.degree = k := by
    by_contra h
    exact mem_support_iff.mp hm (hD.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, hd]
  ring

/-- An explicit finite cover of the projective base locus by representatives
in the three standard affine charts. -/
theorem finite_projective_base (f : Polynomial →ₗ[ℂ] ℂ) (k b : ℕ)
    (hk : k ≤ 3) (hb : 4 ≤ b) :
    ∃ u : Finset (Fin 3 → ℂ),
      (∀ p ∈ u, p ≠ 0 ∧ IsBasePoint f k b p) ∧
      ∀ p : Fin 3 → ℂ, p ≠ 0 → IsBasePoint f k b p →
        ∃ q ∈ u, ∃ c : ℂ, c ≠ 0 ∧ p = c • q := by
  classical
  let U (i : Fin 3) := {p : Fin 3 → ℂ | p i = 1 ∧ IsBasePoint f k b p}
  have hfin (i : Fin 3) : (U i).Finite := by
    refine finite_base_locus f k b hk hb (U i) ?_ (fun _ h => h.2)
    intro p hp q hq hpq
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hpq
    refine ⟨X j - C (q j) * X i,
      (isHomogeneous_X ℂ j).sub (isHomogeneous_C_mul_X _ _), ?_, ?_⟩
    · rw [map_sub, map_mul, eval_X, eval_C, eval_X, hp.1, mul_one]
      exact sub_ne_zero.mpr hj
    · rw [map_sub, map_mul, eval_X, eval_C, eval_X, hq.1, mul_one, sub_self]
  have hs := Set.finite_iUnion hfin
  refine ⟨hs.toFinset, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs.mem_toFinset.mp hp)
    refine ⟨?_, hi.2⟩
    intro h
    have hz : p i = 0 := congrFun h i
    exact zero_ne_one (hz.symm.trans hi.1)
  intro p hp hbase
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
  change p i ≠ 0 at hi
  refine ⟨(p i)⁻¹ • p, hs.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i, ?_⟩),
    p i, hi, (smul_inv_smul₀ hi p).symm⟩
  refine ⟨inv_mul_cancel₀ hi, ?_⟩
  intro D hD hd
  rw [eval_smul_of_homogeneous hD, hbase D hD hd, mul_zero]

end TernarySeptic

end
