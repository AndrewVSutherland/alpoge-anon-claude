module
public import P.AbcPolynomialMethod.WittGroupRepresentations.FinrankBound
public import P.AbcPolynomialMethod.NumberFieldAbcTriples.HNeIsHomogeneous
public import P.AbcPolynomialMethod.ArtinHasseExponentials.LiftIdentity

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open MvPolynomial WittCoordinatePolynomials
open scoped NNReal

def coeffEqSupport (m r₀ B l s κ : ℕ) (hZeroGe signType_3 : ℝ≥0) (t : ℝ) : FrameElimCondition where
  n := m + 1
  r₀ := r₀
  B := B
  θ := t / (20 * (m + 1))
  g e := t * ((e - 1) * l - (s + 2) * e)
  hZeroGe := hZeroGe
  signType_3 := signType_3
  γ₁ := t * ((hZeroGe + signType_3) * (l + s) + 1)
  g₂ := t * (2 * κ + 4 - 1 / 2)
  γ₂ := t * (3 / 5 * (3 * κ + 5))
  primrecGtUnpair_2 := (t / (20 * (m + 1)) / 2) ^ Fintype.card (WittCoordinatePolynomials.elimInr (depInProof_17 (m + 1)))

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {N : ℝ}

theorem primeSubmoduleEqZero {x y : submoduleInProof_6 (IhCases (Pt (ZMod (p ^ (m + 1)))))}
    (h : x.eval (submoduleSubfield_11 p (ResidueGeometry.PrimeFieldClosure p) (m + 1) N) ≤ y.eval (submoduleSubfield_11 p (ResidueGeometry.PrimeFieldClosure p) (m + 1) N)) : primeSubmodule_2 p (m + 1) N x y = 0 := by
  rw [primeSubmodule_2, valueEqZero_276 h, zero_div]

theorem atomBound {K : Type} [Field K] [CharP K p] {d B : ℕ} {Ξ : (Fin d → ℤ) → Pt ℤ} {T : Finset (Fin 7)} {θ θ' : ℝ}
    {y : Pt (ZMod (p ^ (m + 1)))} {z : Fin d → ℤ} (hy : ∀ l, y l = (Ξ z l : ZMod (p ^ (m + 1))))
    (h : ∀ Q ∈ submoduleDep p (depInProof_17 (m + 1)) K 1 N, (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
      Q ∈ submoduleDep_4 _ K (wittVector_2 p K (Ξ ω)) (valuationLtOne_2 T) (θ * N)) → Q ∈ submoduleDep_4 _ K (wittVector_2 p K (Ξ z)) (valuationLtOne_2 T) (θ' * N)) :
    (submoduleInProof_6.atom (IhCases.t y T θ')).eval (submoduleSubfield_11 p K (m + 1) N) ≤
      (up _ (submoduleInProof_6.submoduleInProof_45 (.atom (.t (Ξ 0) T θ)) ((normLePow d B).map fun ω => .atom (.t (Ξ ω) T θ)))).eval
        (submoduleSubfield_11 p K (m + 1) N) := by
  rw [mvPolynomialIdentity_176, depIff]
  intro Q hQ
  have hω : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ submoduleDep_4 _ K (wittVector_2 p K (Ξ ω)) (valuationLtOne_2 T) (θ * N) ⊓ submoduleDep_5 p _ K N := by
    intro ω hb
    have := (submoduleIffEval_3.1 hQ).2 _ (List.mem_map.2 ⟨ω, memMapMemToListMem hb, rfl⟩)
    rwa [submoduleInProof_6.atomIdentity, submoduleInProof_329, depIdentity_12] at this
  have hO := (hω 0 fun _ => ⟨le_rfl, Int.natCast_nonneg B⟩).2
  rw [submoduleInProof_6.atomIdentity, submoduleSubfield_11, depIdentity_12, submoduleDepIdentity_2 fun l _ => hy l]
  exact ⟨h Q (submoduleDepBound_14 hO) fun ω hb => (hω ω hb).1, hO⟩

theorem zDivisibility_2 {z : ℤ} (h : IsUnit (z : ZMod (p ^ (m + 1)))) : ¬ (p : ℤ) ∣ z := by
  intro hz
  have h1 := h.map (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p))
  rw [map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd z p).2 hz] at h1
  exact not_isUnit_zero h1

theorem addBound_471 {l κ δ T₁ : ℕ} {T : ℝ} (coefficientNormInProof : 1 ≤ T₁) (hδ : δ ≤ κ) (hT : T₁ * (l + 1) + 20 ≤ T) :
    20 ≤ T ∧ ∃ k G G' : ℕ, (k : ℝ) * T₁ ≤ T ∧ (T - k * T₁) * l ≤ T ∧ δ * k ≤ G' ∧ δ * k + G ≤ 2 * G' ∧
      (2 * κ + 4) * T ≤ G ∧ 2 * (G' : ℝ) ≤ (3 * κ + 4) * T + 3 := by
  have h1 : (1 : ℝ) ≤ T₁ := by exact_mod_cast coefficientNormInProof
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hMulBound_30 : (δ : ℝ) ≤ κ := by exact_mod_cast hδ
  have hPowEqLeTrans_4 : 20 ≤ T := by nlinarith
  have hq : 0 ≤ T / T₁ := div_nonneg (by linarith) (by linarith)
  set k := ⌊T / T₁⌋₊
  set G := ⌈(2 * κ + 4) * T⌉₊
  have hk1Impl : (k : ℝ) * T₁ ≤ T := (le_div_iff₀ (by linarith)).1 (Nat.floor_le hq)
  have hk2Impl : T < (k + 1) * T₁ := (div_lt_iff₀ (by linarith)).1 (Nat.lt_floor_add_one _)
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkT : (k : ℝ) ≤ T := by nlinarith
  have hG1Impl : (2 * κ + 4) * T ≤ G := Nat.le_ceil _
  have hG2Impl : (G : ℝ) < (2 * κ + 4) * T + 1 := Nat.ceil_lt_add_one (by positivity)
  have hdk : (δ : ℝ) * k ≤ κ * T := mul_le_mul hMulBound_30 hkT hk0Impl (Nat.cast_nonneg κ)
  have hMulEqBy_214 : δ * k ≤ G := by
    have : ((δ * k : ℕ) : ℝ) ≤ G := by push_cast; nlinarith
    exact_mod_cast this
  refine ⟨hPowEqLeTrans_4, k, G, (δ * k + G + 1) / 2, hk1Impl, ?_, by omega, by omega, hG1Impl, ?_⟩
  · have : (T - k * T₁) * l ≤ T₁ * l := mul_le_mul_of_nonneg_right (by linarith) hl
    nlinarith
  · have h2 : 2 * ((δ * k + G + 1) / 2) ≤ δ * k + G + 1 := Nat.mul_div_le _ _
    have h3 : ((2 * ((δ * k + G + 1) / 2) : ℕ) : ℝ) ≤ ((δ * k + G + 1 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    nlinarith

theorem signTypeLePrimeSubmodule {r₀ B₀ l s κ : ℕ} {hZeroGe signType_3 : ℝ≥0} {t : ℝ} (ha : hZeroGe ≤ 3 / 5) (hb : signType_3 ≤ 3 / 5) (ht : 0 < t)
    (hK : t * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s + 1 : ℕ)) + 3 * κ + 6) = 1)
    (hN : (8 * (m + 1) ^ 2 : ℕ) * (l + 1) + 20 ≤ t * N) (hN' : (Fintype.card (WittCoordinatePolynomials.elimInr (depInProof_17 (m + 1))) : ℝ) ≤ N)
    {h : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)} {δ : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) (hδ : δ ≤ κ)
    (hc : grpOver p _ _ h ∈ submoduleInProof_123 p (ResidueGeometry.PrimeFieldClosure p) m (r₀ ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ)
    (x y : ZMod (p ^ (m + 1))) (hy : IsUnit y) (hxy : IsUnit (x + y)) :
    (coeffEqSupport m r₀ B₀ l (s + 1) κ hZeroGe signType_3 t).primrecGtUnpair_2 ≤ primeSubmodule_2 p (m + 1) N
      (.atom (.t ![x, y, x, y, 0, 0, 0] Finset.univ (coeffEqSupport m r₀ B₀ l (s + 1) κ hZeroGe signType_3 t).θ))
      (up _ (coeffEqSupport m r₀ B₀ l (s + 1) κ hZeroGe signType_3 t).k₂) := by
  set c := coeffEqSupport m r₀ B₀ l (s + 1) κ hZeroGe signType_3 t
  obtain ⟨hu, k, G, G', hk1Impl, hk2Impl, hd1Impl, hd2Impl, hG, hG'⟩ :=
    addBound_471 (T₁ := 8 * (m + 1) ^ 2) (Nat.one_le_iff_ne_zero.2 (by positivity)) hδ hN
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have inlInr : 0 < N := by nlinarith
  have hθ : 0 < c.θ := by show 0 < t / (20 * (m + 1)); positivity
  have hw : 0 < c.θ * N := mul_pos hθ inlInr
  have hNBound_7 : 20 * ((m + 1) * (c.θ * N)) = t * N := by
    show 20 * ((m + 1) * (t / (20 * (m + 1)) * N)) = t * N
    field_simp
  have hw1 : c.θ * N ≤ (m + 1) * (c.θ * N) := by nlinarith
  have hKN : t * N * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s + 1 : ℕ)) + 3 * κ + 6) = N := by
    rw [mul_comm t N, mul_assoc, hK, mul_one]
  have hTotalDegreeLePow : grpOver p _ _ (h ^ k) ∈ submoduleInProof_123 p (ResidueGeometry.PrimeFieldClosure p) m (r₀ ^ 2) l (t * N) (s + 1) (δ * k : ℕ) := by
    have := powMemSubmodule_8 hc k
    rw [← map_pow] at this
    refine submoduleBound_40 (submoduleBound_33 hl (Nat.cast_nonneg s) (by positivity) hk1Impl hk2Impl) (le_of_eq (by push_cast; ring)) this
  have key : ∀ Q ∈ submoduleDep_6 p (depInProof_17 (m + 1)) (ResidueGeometry.PrimeFieldClosure p) 1 (c.θ * N),
      hcoordEachInl p _ m G' * Q ∈ mvPolynomialIffAeval p _ _ N (c.k₂.eval (submoduleInProof_329 p (ResidueGeometry.PrimeFieldClosure p) m N)) := fun Q hQ =>
    mulMemEval c (pow_ne_zero k h0) (hh.pow k) hd1Impl hd2Impl hTotalDegreeLePow hw.le ha hb (by positivity)
      (fun e he _ => by
        have heImpl : (1 : ℝ) ≤ e := by exact_mod_cast he
        have h2 : (m + 1) * (c.θ * N) ≤ e * ((m + 1) * (c.θ * N)) := le_mul_of_one_le_left (by positivity) heImpl
        have h3 : e * (c.θ * N) ≤ e * ((m + 1) * (c.θ * N)) := mul_le_mul_of_nonneg_left hw1 (by positivity)
        show (t * ((e - 1) * l - ((s + 1 : ℕ) + 2) * e) + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤ _
        push_cast
        nlinarith)
      (by
        show (hZeroGe + signType_3 : ℝ) * (t * N * (l + (s + 1))) + 4 * (c.θ * N) < t * ((hZeroGe + signType_3) * (l + (s + 1 : ℕ)) + 1) * N
        push_cast
        nlinarith)
      (by
        simp only [show c.r₀ = r₀ from rfl]
        push_cast at hKN ⊢
        nlinarith)
      (by
        show (t * (2 * κ + 4 - 1 / 2) + 2 * c.θ) * N + 3 * (c.θ * N) < G
        nlinarith)
      (by
        show 3 / 5 * (2 * (G' : ℝ)) + c.θ * N ≤ t * (3 / 5 * (3 * κ + 5)) * N
        nlinarith) hQ
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hF : ev _ _ (evalNeZero_5 p (ResidueGeometry.PrimeFieldClosure p) ![x, y, x, y, 0, 0, 0]) (hcoordEachInl p _ m G') ≠ 0 :=
    wittVectorNeZero G' (zDivisibility_2 (m := m) (by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_zero] using hy)) (zDivisibility_2 (m := m) (by simpa only [Int.cast_add, Int.cast_natCast,
      ZMod.natCast_zmod_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hxy))
  have hpos : (0 : ℝ) < Module.finrank (ResidueGeometry.PrimeFieldClosure p) (DualSubmoduleDepCarrier p (depInProof_17 (m + 1)) (ResidueGeometry.PrimeFieldClosure p) N) := by
    have hfin : {a : ProjectiveVarietiesCondition (depInProof_17 (m + 1)) | asIdealEqP p 1 a < N}.Finite :=
      (depBound_4 (p := p) (dep := depInProof_17 (m + 1)) N).subset fun a (h : asIdealEqP p 1 a < N) => le_of_lt h
    have h0 : (0 : ProjectiveVarietiesCondition (depInProof_17 (m + 1))) ∈ {a : ProjectiveVarietiesCondition (depInProof_17 (m + 1)) | asIdealEqP p 1 a < N} := by
      show Finsupp.weight _ 0 < N
      rw [map_zero]
      exact inlInr
    rw [Subspace.dual_finrank_eq, finrankEqDep_4]
    exact Nat.cast_pos.2 ((Set.ncard_pos hfin).2 ⟨0, h0⟩)
  have hr := finrankBound_60 hF key
  rw [primeSubmodule_2, mvPolynomialIdentity_176, submoduleInProof_6.atomIdentity, le_div_iff₀ hpos]
  exact (cardLeFinrank_2 hθ inlInr hN').trans hr

theorem vanishingIdealIff : SignTypeCondition_3 primeSubmodule_2 := by
  obtain ⟨s₀, hs₀⟩ := hNeIsHomogeneous
  refine ⟨2 * s₀ + 3, fun r₀ L hZeroGe signType_3 _ ha _ hb => ?_⟩
  have ha' : (hZeroGe : ℝ) ≤ 3 / 5 := by exact_mod_cast ha
  have hb' : (signType_3 : ℝ) ≤ 3 / 5 := by exact_mod_cast hb
  have hs : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg s₀
  obtain ⟨m, κ, hcert⟩ := hs₀ ⌈L⌉₊
  have hValueNonneg_22 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set l := ⌈L⌉₊
  have hden : (0 : ℝ) < 2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6 := by positivity
  set t : ℝ := 1 / (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6)
  have ht : 0 < t := one_div_pos.2 hden
  have hK : t * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6) = 1 := one_div_mul_cancel hden.ne'
  set M := ⌈20 * (m + 1) * ((r₀ ^ 2 : ℕ) + 1) / t⌉₊
  obtain ⟨B₁, hB₁⟩ := combIdentity 3 (m + 1) M
  obtain ⟨B₂, hB₂⟩ := combIdentity 2 (m + 1) M
  set c := coeffEqSupport m r₀ (max B₁ B₂) l (s₀ + 1) κ hZeroGe signType_3 t
  have hθ : 0 < c.θ := by show 0 < t / (20 * (m + 1)); positivity
  have evalAeval_10 : ((r₀ ^ 2 + 1 : ℕ) : ℝ) ≤ M * c.θ := by
    push_cast
    have hM : 20 * (m + 1) * ((r₀ ^ 2 : ℕ) + 1) / t ≤ (M : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ ht] at hM
    show _ ≤ (M : ℝ) * (t / (20 * (m + 1)))
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    push_cast at hM
    linarith
  set Xb : ℝ := (8 * (m + 1) ^ 2 : ℕ) * (l + 1) + 20
  refine ⟨c, t, l, Xb / t + Fintype.card (WittCoordinatePolynomials.elimInr (depInProof_17 (m + 1))), (max B₁ B₂ + r₀ ^ 2 + κ + 1 : ℕ),
    rfl, rfl, rfl, Nat.succ_pos m, ht, Nat.le_ceil L, hθ, by show 0 < (c.θ / 2) ^ _; positivity, fun e he _ => ?_,
    by show 0 ≤ t * _; positivity, ?_, by show 0 ≤ t * _; positivity, ?_, fun p _ N hp hN _ => ?_⟩
  · have heImpl : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    show t * ((e - 1) * l - (2 * s₀ + 3) * e) ≤ t * ((e - 1) * l - ((s₀ + 1 : ℕ) + 2) * e)
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) ht.le
  · show t * ((hZeroGe + signType_3) * (l + (s₀ + 1 : ℕ)) + 1) ≤ t * ((hZeroGe + signType_3) * l + (2 * s₀ + 3))
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) ht.le
  · show t * (3 / 5 * (3 * κ + 5)) < t * (2 * κ + 4 - 1 / 2)
    exact mul_lt_mul_of_pos_left (by linarith) ht
  have hp' : max B₁ B₂ + r₀ ^ 2 + κ + 1 ≤ p := by exact_mod_cast hp
  have eqnsInProof_3 : 0 < Xb := by positivity
  have hN' : (Fintype.card (WittCoordinatePolynomials.elimInr (depInProof_17 (m + 1))) : ℝ) ≤ N := by
    have := div_pos eqnsInProof_3 ht
    linarith
  have inlInr : 0 < N := by
    have := div_pos eqnsInProof_3 ht
    have := (Nat.cast_nonneg (Fintype.card (WittCoordinatePolynomials.elimInr (depInProof_17 (m + 1)))) : (0 : ℝ) ≤ _)
    linarith
  have hNt : Xb ≤ t * N := by
    have : Xb / t ≤ N := by linarith
    rw [div_le_iff₀ ht] at this
    linarith
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hNBound_7 : 0 < c.θ * N := mul_pos hθ inlInr
  have hvalImpl : ∀ {d : ℕ} (z : Fin d → ZMod (p ^ (m + 1))), (fun i => (((z i).val : ℤ) : ZMod (p ^ (m + 1)))) = z :=
    fun z => funext fun i => by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨fun z z' T T' θ' hT hz _ => primeSubmoduleEqZero ?_, fun z z' T T' θ' hT hz _ => primeSubmoduleEqZero ?_,
    fun q hq z => primeSubmoduleEqZero ?_, fun v z => primeSubmoduleEqZero ?_, fun x y hy hxy => ?_⟩
  · exact submoduleSubfieldBound_5 hT hz
  · exact submoduleSubfieldBound_4 hT hz
  · have he : q.2 ≤ r₀ ^ 2 := (Finset.mem_Icc.1 (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).2).2
    rw [FrameElimCondition.a]
    refine atomBound (Ξ := sig q.1 q.2) (z := fun i => ((z i).val : ℤ))
      (fun l => (congrArg (fun w => sig q.1 q.2 w l) (hvalImpl z)).symm.trans (sigIdentity_4 _ _ _ l)) fun Q hQ hω => ?_
    have hg : ∀ ω : Fin 3 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B₁) → Q ∈ submoduleDep_4 _ _
        (wittVector_2 p _ fun l => eval ω (sig q.1 q.2 X l)) (valuationLtOne_2 ackMembership) (4 * c.θ * N + c.θ * N) := fun ω hb => by
      rw [mvPolynomialEqSig, show 4 * c.θ * N + c.θ * N = 5 * c.θ * N by ring]
      exact hω ω fun i => ⟨(hb i).1, (hb i).2.trans (by exact_mod_cast le_max_left B₁ B₂)⟩
    have := hB₁ p (by omega) _ (Fin 7) (depInProof_17 (m + 1)) (fun l => sig q.1 q.2 X l) (r₀ ^ 2 + 1) ackMembership N (c.θ * N)
      (4 * c.θ * N) Q (addBound_93 m) (fun l => (mvPolynomialLeAdd_11 _ _ l).trans (by omega)) hNBound_7
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right evalAeval_10 inlInr.le) hQ hg (fun i => ((z i).val : ℤ))
    rwa [mvPolynomialEqSig] at this
  · rw [FrameElimCondition.d]
    refine atomBound (Ξ := univToList_2 v) (z := fun i => ((z i).val : ℤ))
      (fun l => (congrArg (fun w => univToList_2 v w l) (hvalImpl z)).symm.trans (castRingHomGt _ _ l)) fun Q hQ hω => ?_
    have hg : ∀ ω : Fin 2 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B₂) → Q ∈ submoduleDep_4 _ _
        (wittVector_2 p _ fun l => eval ω (univToList_2 v X l)) (valuationLtOne_2 Finset.univ) (2 * c.θ * N + c.θ * N) := fun ω hb => by
      rw [mvPolynomialIdentity_184, show 2 * c.θ * N + c.θ * N = 3 * c.θ * N by ring]
      exact hω ω fun i => ⟨(hb i).1, (hb i).2.trans (by exact_mod_cast le_max_right B₁ B₂)⟩
    have := hB₂ p (by omega) _ (Fin 7) (depInProof_17 (m + 1)) (fun l => univToList_2 v X l) 1 Finset.univ N (c.θ * N)
      (2 * c.θ * N) Q (addBound_93 m) (mvPolynomialLeOne_21 v) hNBound_7
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((by simp : ((1 : ℕ) : ℝ) ≤ ((r₀ ^ 2 + 1 : ℕ) : ℝ)).trans evalAeval_10) inlInr.le) hQ hg (fun i => ((z i).val : ℤ))
    rwa [mvPolynomialIdentity_184] at this
  · obtain ⟨h, δ, h0, hh, hδ, hc⟩ := hcert p (ResidueGeometry.PrimeFieldClosure p) (r₀ ^ 2) (by omega) (by omega)
    exact signTypeLePrimeSubmodule ha hb ht hK hNt hN' h0 hh hδ hc x y hy hxy

end ArithmeticProofFramework.PrimePowerModules
