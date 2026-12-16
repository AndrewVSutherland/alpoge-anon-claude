module
public import P.FlatIntegralEstimates.SignTypeTables.FinrankBoundBound
public import P.FlatIntegralEstimates.SignTypeTables.Approx

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.PrimePowerModules
open Ultralimits

variable {X : matrixInProof_7} {R : UltrafilterFilterAtTopUniformOnData} {δ : ℝ} {a b c : ℕ → ℕ}

section subringInProof_10
variable {τ : Fin 7 → ℝ≥0} (W : TightValInvCornerData X R τ) (s : UltrafilterTendstoAtTopRepData)
private theorem TightValInvCornerData.atomEqEval (x : IhCases (Pt uniformOnInProof)) : W.ev s (.atom x) = (s.S R.n x).eval W.val := by
  simp [TightValInvCornerData.ev, submoduleInProof_6.atomIdentity_2]
private theorem TightValInvCornerData.submoduleEvalIdentityEq (x y : submoduleInProof_6 (IhCases (Pt uniformOnInProof))) : W.ev s (x ⊔ y) = W.ev s x ⊔ W.ev s y := by
  simp [TightValInvCornerData.ev, submoduleInProof_6.accCardIdentity_3, submoduleInProof_6.evalIdentity_23]

private theorem TightValInvCornerData.aevalIdentity_51 (x : submoduleInProof_6 (IhCases (Pt ℤ))) :
    W.ev s (up _ x) = x.eval fun a => W.ev s (.atom (a.map fun z l => (z l : uniformOnInProof))) := by
  simp [TightValInvCornerData.ev, up, submoduleInProof_6.evalIdentity_8, submoduleInProof_6.evalIdentity_17, submoduleInProof_6.atomIdentity_2]; rfl
private theorem TightValInvCornerData.aevalIdentitySubmoduleEq_2 (x y : submoduleInProof_6 (IhCases (Pt ℤ))) :
    W.ev s (up _ (x ⊓ y)) = W.ev s (up _ x) ⊓ W.ev s (up _ y) := by
  simp only [TightValInvCornerData.aevalIdentity_51, submoduleInProof_6.evalIdentity_20]
private theorem TightValInvCornerData.aevalIdentitySubmoduleEq (x y : submoduleInProof_6 (IhCases (Pt ℤ))) :
    W.ev s (up _ (x ⊔ y)) = W.ev s (up _ x) ⊔ W.ev s (up _ y) := by
  simp only [TightValInvCornerData.aevalIdentity_51, submoduleInProof_6.evalIdentity_23]
private theorem atomIdentity_3 (ω : Fin 7 → ℝ≥0) (γ : ℝ) : up uniformOnInProof (.atom (.c ω γ)) = .atom (.c ω γ) := rfl
private theorem atomIdentity_4 (γ : ℝ) : up uniformOnInProof (FrameElimCondition.o γ) = .atom (.t 0 {6} γ) := by
  show submoduleInProof_6.atom (IhCases.t (fun l => ((0 : Pt ℤ) l : uniformOnInProof)) {6} γ) = _
  congr

private theorem TightValInvCornerData.submoduleBound_101 (x₀ : submoduleInProof_6 (IhCases (Pt ℤ))) (l : List (submoduleInProof_6 (IhCases (Pt ℤ)))) :
    W.ev s (up _ x₀) ≤ W.ev s (up _ (.submoduleInProof_45 x₀ l)) ∧ ∀ x ∈ l, W.ev s (up _ x) ≤ W.ev s (up _ (.submoduleInProof_45 x₀ l)) := by
  simp only [TightValInvCornerData.aevalIdentity_51]; exact (submoduleInProof_6.submoduleIffEval _).1 le_rfl

private theorem TightValInvCornerData.depInProof_85 (t : FamElimInrDepNilData R.n → ℝ≥0) : (s.M R.n).eval W.val ≤ W.val ⟨0, 0, t, 0⟩ := by
  simp only [UltrafilterTendstoAtTopRepData.M]
  refine W.corner t _ fun β => (((submoduleInProof_6.submoduleIffEval_2 W.val).1 le_rfl).2 _
    (List.mem_map.2 ⟨β, Finset.mem_toList.2 (Finset.mem_univ β), rfl⟩)).trans ?_
  rw [submoduleInProof_6.evalIdentity_20, submoduleInProof_6.atomIdentity, submoduleInProof_6.atomIdentity]; exact inf_le_right

private def DistCondition {n : ℕ} (x : DepTightData (Pt uniformOnInProof) n) : Prop := x.y = 0 ∧ x.s ≤ x.t ∧ x.ElimInrCondition_2
private theorem forAllDataIff {α : Type} (q : α → Prop) (x y : submoduleInProof_6 α) : (x ⊓ y).ForAllDataInProof q ↔ x.ForAllDataInProof q ∧ y.ForAllDataInProof q := Iff.rfl
private theorem distConditionIntegralIdentity {n : ℕ} (β : FamElimInrDepNilData n) (α : ℝ) : DistCondition (UltrafilterTendstoAtTopRepData.integralIdentity n β α : DepTightData (Pt uniformOnInProof) n) :=
  ⟨rfl, le_rfl, .inl fun h => by simpa [UltrafilterTendstoAtTopRepData.integralIdentity] using congrFun h β⟩
private theorem rangeIdentity {n : ℕ} (hn : 0 < n) (l : Fin 7) : ∃ β : FamElimInrDepNilData n, β.submatrixIdentity = l := by
  cases l using Fin.lastCases with
  | last => exact ⟨none, rfl⟩
  | cast i => exact ⟨some (i, ⟨0, hn⟩), rfl⟩
private theorem distConditionDep {n : ℕ} (hn : 0 < n) {ω : Fin 7 → ℝ≥0} (hω : ω ≠ 0) (γ : ℝ) :
    DistCondition (s.aevalEqRange n ω γ : DepTightData (Pt uniformOnInProof) n) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hω
  obtain ⟨β, rfl⟩ := rangeIdentity hn l
  exact ⟨rfl, zero_le, .inr fun h => hl (by simpa [UltrafilterTendstoAtTopRepData.aevalEqRange] using congrFun h β)⟩
private theorem depSubmodule_5 (n : ℕ) : (s.M n : submoduleInProof_6 (DepTightData (Pt uniformOnInProof) n)).ForAllDataInProof DistCondition := by
  simp only [UltrafilterTendstoAtTopRepData.M, submoduleInProof_6.submoduleIffForAllData, submoduleInProof_6.atomIff, List.mem_map, Finset.mem_toList]
  refine ⟨distConditionIntegralIdentity _ _, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨distConditionIntegralIdentity _ _, rfl, zero_le, .inr fun h => by simpa using congrFun h β⟩
private theorem depSubmodule_4 {n : ℕ} (hn : 0 < n) : (s.idealMvPowerSeries n : submoduleInProof_6 (DepTightData (Pt uniformOnInProof) n)).ForAllDataInProof DistCondition := by
  refine (forAllDataIff _ _ _).2 ⟨depSubmodule_5 s n, ?_⟩
  simp only [submoduleInProof_6.forAllData, submoduleInProof_6.atomIff, List.mem_map, Finset.mem_toList]
  exact ⟨distConditionDep s hn one_ne_zero 1, by rintro _ ⟨β, -, rfl⟩; exact distConditionIntegralIdentity _ _⟩

private theorem TightValInvCornerData.evalMemTight {z} (hz : IntegralIdentityLogCondition R τ z) {x : submoduleInProof_6 (DepTightData (Pt uniformOnInProof) R.n)} (hx : x.ForAllDataInProof DistCondition) :
    x.eval W.val ∈ W.Tight z := by
  refine submoduleInProof_6.ForAllDataInProof.evalBoundInProof_2 W.val (W.hTightMembership_2 z hz) (W.hTightMembership z hz) (hx.mono ?_)
  rintro ⟨y, s, t, β⟩ ⟨rfl, hst, hp⟩
  have := W.valuationPrimesMembership ⟨z, s, t, β⟩ hz hp
  rwa [W.val_inv z s t β hz hst] at this
private theorem TightValInvCornerData.depMemTight (hn : 0 < R.n) {z} (hz : IntegralIdentityLogCondition R τ z) {T : Finset (Fin 7)} (hT : T.Nonempty) (θ : ℝ) :
    W.val (s.isOpenMemTarget R.n z T θ) ∈ W.Tight z := by
  obtain ⟨l, hl⟩ := hT
  obtain ⟨β, hβ⟩ := rangeIdentity hn l
  exact W.valuationPrimesMembership (s.isOpenMemTarget R.n z T θ) hz (.inl fun h => by simpa [UltrafilterTendstoAtTopRepData.isOpenMemTarget, hβ, hl] using congrFun h β)
private theorem depthInProof_9 (hτ : ∀ l, 0 < τ l) : IntegralIdentityLogCondition R τ 0 := by
  convert tendstoFilterGt R hτ 0 using 1

variable {W} {u : ℕ → ℕ} {g : ℝ} (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hg : 0 ≤ g)
include hu hg

private theorem TightValInvCornerData.valueNonpos_22 {S S' : W.𝔏} (h : S ≤ S') : W.ixImpl u g S S' ≤ 0 :=
  (W.finBound_2 u g S S' hu hg).trans (by rw [RealValuedLattice.relEqZero h, mul_zero])

end subringInProof_10

section
variable {τ : Fin 7 → ℝ≥0} (W : TightValInvCornerData X R τ) (s : UltrafilterTendstoAtTopRepData) (hτ : ∀ l, 0 < τ l) (hn : 0 < R.n)
include hτ hn

set_option linter.unusedSectionVars false in
theorem TightValInvCornerData.atomMemTight_2 {z} (hz : IntegralIdentityLogCondition R τ z) {T : Finset (Fin 7)} (hT : T.Nonempty) (θ : ℝ) :
    W.ev s (.atom (.t z T θ)) ∈ W.Tight z := by
  rw [W.atomEqEval]; simp only [UltrafilterTendstoAtTopRepData.S, submoduleInProof_6.evalIdentity_23, submoduleInProof_6.evalIdentity_20, submoduleInProof_6.atomIdentity]
  exact W.hTightMembership_2 z hz _ (W.hTightMembership z hz _ (W.evalMemTight hz (depSubmodule_5 s _)) _ (W.depMemTight s hn hz hT θ)) _
    (W.evalMemTight hz (depSubmodule_4 s hn))

set_option linter.unusedSectionVars false in
theorem TightValInvCornerData.atomMemTight {z} (hz : IntegralIdentityLogCondition R τ z) {ω : Fin 7 → ℝ≥0} (hω : ω ≠ 0) (γ : ℝ) :
    W.ev s (.atom (.c ω γ)) ∈ W.Tight z := by
  rw [W.atomEqEval]; simp only [UltrafilterTendstoAtTopRepData.S, submoduleInProof_6.evalIdentity_23, submoduleInProof_6.evalIdentity_20, submoduleInProof_6.atomIdentity]
  exact W.hTightMembership_2 z hz _ (W.hTightMembership z hz _ (W.evalMemTight hz (depSubmodule_5 s _)) _
    (W.evalMemTight (x := .atom _) hz (distConditionDep s hn hω γ))) _ (W.evalMemTight hz (depSubmodule_4 s hn))

theorem TightValInvCornerData.tightMembership {x : submoduleInProof_6 (IhCases (Pt ℤ))} (hx : x.ForAllDataInProof IhCases.SubringLamCondition) : W.ev s (up _ x) ∈ W.Tight 0 := by
  have h0 : IntegralIdentityLogCondition R τ 0 := depthInProof_9 hτ
  rw [W.aevalIdentity_51]
  refine submoduleInProof_6.ForAllDataInProof.evalBoundInProof_2 _ (W.hTightMembership_2 0 h0) (W.hTightMembership 0 h0) (hx.mono ?_)
  rintro (⟨y, T, θ⟩ | ⟨ω, γ⟩) h
  · have := W.atomMemTight_2 s hτ hn (tendstoFilterGt R hτ y) h.1 θ
    rwa [W.valuationPrimesIdentity] at this
  · obtain ⟨l, hl⟩ := h.2.1
    exact W.atomMemTight s hτ hn h0 (fun h' => by simp [h'] at hl) γ

theorem TightValInvCornerData.evalNonpos {u g z} (θ : ℝ) (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hd : 0 < (valuationSubringInProof.fin u).depth R)
    (h2 : 2 * (valuationSubringInProof.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : IntegralIdentityLogCondition R τ z) (e : z 6 = coeffEqSupport u) :
    W.ixImpl u (g * s.N) (W.ev s (.atom (.t z {6} θ))) (W.ev s (up _ (FrameElimCondition.o (g + θ)))) ≤ 0 := by
  have h0 : IntegralIdentityLogCondition R τ 0 := depthInProof_9 hτ
  have hg' : 0 ≤ g * s.N := mul_nonneg hg s.valuePos_7.le
  have e6 : (s.isOpenMemTarget R.n (0 : Pt uniformOnInProof) {6} (g + θ)) =
      ⟨0, (s.isOpenMemTarget R.n z {6} θ).s, 0, (s.isOpenMemTarget R.n z {6} θ).β - g * s.N⟩ := by
    simp only [UltrafilterTendstoAtTopRepData.isOpenMemTarget, DepTightData.mk.injEq, true_and]; ring
  have hcon := W.con u (g * s.N) z (s.isOpenMemTarget R.n z {6} θ).s (s.isOpenMemTarget R.n z {6} θ).β hu hd h2 hg' hz e
    (fun b => by simp [UltrafilterTendstoAtTopRepData.isOpenMemTarget])
  rw [← e6] at hcon
  rw [atomIdentity_4, W.atomEqEval, W.atomEqEval]; simp only [UltrafilterTendstoAtTopRepData.S, submoduleInProof_6.evalIdentity_23, submoduleInProof_6.evalIdentity_20, submoduleInProof_6.atomIdentity]
  set M := (s.M R.n).eval W.val
  set O := (s.idealMvPowerSeries R.n).eval W.val
  set A := W.val (s.isOpenMemTarget R.n z {6} θ)
  set B := W.val (s.isOpenMemTarget R.n (0 : Pt uniformOnInProof) {6} (g + θ))
  have lamGt_4 : ∀ z, IntegralIdentityLogCondition R τ z → M ∈ W.Tight z := fun z hz => W.evalMemTight hz (depSubmodule_5 s _)
  have tA : A ∈ W.Tight z := W.depMemTight s hn hz (Finset.singleton_nonempty 6) θ
  have tB : B ∈ W.Tight 0 := W.depMemTight s hn h0 (Finset.singleton_nonempty 6) _
  have k1Impl := W.valuationPrimesLeAdd_2 u _ z (M ⊓ B ⊔ O) hu hg' hz _ (W.hTightMembership z hz _ (lamGt_4 z hz) _ tA) _ (W.evalMemTight hz (depSubmodule_4 s hn))
  have k2Impl := TightValInvCornerData.valueNonpos_22 hu hg' (le_sup_right : O ≤ M ⊓ B ⊔ O)
  have k3 := W.addBound_25 u _ (M ⊓ A) (M ⊓ B) (M ⊓ B ⊔ O) hu hg'
  have k4 := TightValInvCornerData.valueNonpos_22 hu hg' (le_sup_left : M ⊓ B ≤ M ⊓ B ⊔ O)
  have k5 := W.valuationPrimesLeAdd u _ 0 (M ⊓ A) hu hg' h0 _ (lamGt_4 0 h0) _ tB
  have k6 := TightValInvCornerData.valueNonpos_22 hu hg' (inf_le_left : M ⊓ A ≤ M)
  have frameInProof_6 := W.addBound_25 u _ (M ⊓ A) A B hu hg'
  have frameInProof_7 := TightValInvCornerData.valueNonpos_22 hu hg' (inf_le_right : M ⊓ A ≤ A)
  have hcon' : W.ixImpl u (g * s.N) A B ≤ 0 := hcon
  linarith

omit hτ hn in
theorem TightValInvCornerData.evalLeDep_2 (x : submoduleInProof_6 (IhCases (Pt uniformOnInProof))) : W.ev s x ≤ (s.M R.n).eval W.val := by
  have hO : (s.idealMvPowerSeries R.n).eval W.val ≤ (s.M R.n).eval W.val := by
    simp only [UltrafilterTendstoAtTopRepData.idealMvPowerSeries, submoduleInProof_6.evalIdentity_20]; exact inf_le_left
  induction x with
  | atom a =>
    rw [W.atomEqEval]
    cases a <;> simp only [UltrafilterTendstoAtTopRepData.S, submoduleInProof_6.evalIdentity_23, submoduleInProof_6.evalIdentity_20, submoduleInProof_6.atomIdentity] <;> exact sup_le inf_le_left hO
  | sup x y hx hy => exact (W.submoduleEvalIdentityEq s x y).trans_le (sup_le hx hy)
  | inf x y hx hy =>
    have e : W.ev s (x ⊓ y) = W.ev s x ⊓ W.ev s y := by simp [TightValInvCornerData.ev, submoduleInProof_6.accCardIdentity_2, submoduleInProof_6.evalIdentity_20]
    exact e.trans_le (inf_le_of_left_le hx)

private theorem TightValInvCornerData.surjectiveIffValuation {u g z} (θ : ℝ) (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hd : 0 < (valuationSubringInProof.fin u).depth R)
    (h2 : 2 * (valuationSubringInProof.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : IntegralIdentityLogCondition R τ z) (e : z 6 = coeffEqSupport u) {S S' H P K : W.𝔏} {r ρ : ℝ}
    (mvPowerSeries_4 : S' ∈ W.Tight z) (logInProof_18 : H ∈ W.Tight z) (evalIff_6 : P ∈ W.Tight 0) (h₁ : RealValuedLattice.rel S (S' ⊔ H) ≤ r)
    (h₂ : RealValuedLattice.rel S' P ≤ ρ) (h₃ : RealValuedLattice.rel S' (W.ev s (.atom (.t z {6} θ))) ≤ r) (YPairCondition : H ≤ K)
    (ConeCondition : P ⊓ W.ev s (up _ (FrameElimCondition.o (g + θ))) ≤ K) :
    W.ixImpl u (g * s.N) S K ≤ (valuationSubringInProof.fin u).depth R * (g * s.N) * (2 * r + ρ) := by
  have h0 : IntegralIdentityLogCondition R τ 0 := depthInProof_9 hτ
  have hg' : 0 ≤ g * s.N := mul_nonneg hg s.valuePos_7.le
  have hd0Impl : 0 ≤ (valuationSubringInProof.fin u).depth R * (g * s.N) := mul_nonneg hd.le hg'
  set T := W.ev s (.atom (.t z {6} θ))
  set O := W.ev s (up _ (FrameElimCondition.o (g + θ)))
  have evalAtomInProof : O ∈ W.Tight 0 := by
    simp only [O, atomIdentity_4]; exact W.atomMemTight_2 s hτ hn h0 (Finset.singleton_nonempty 6) _
  have b : ∀ {X Y : W.𝔏} {t : ℝ}, RealValuedLattice.rel X Y ≤ t → W.ixImpl u (g * s.N) X Y ≤ (valuationSubringInProof.fin u).depth R * (g * s.N) * t :=
    fun h => (W.finBound_2 u _ _ _ hu hg').trans (mul_le_mul_of_nonneg_left h hd0Impl)
  have k1Impl := W.addBound_25 u _ S (S' ⊔ H) K hu hg'
  have k2Impl := W.valuationPrimesLeAdd_2 u _ z K hu hg' hz _ mvPowerSeries_4 _ logInProof_18
  have k3 := TightValInvCornerData.valueNonpos_22 hu hg' YPairCondition
  have k4 := W.addBound_25 u _ S' (P ⊓ O) K hu hg'
  have k5 := TightValInvCornerData.valueNonpos_22 hu hg' ConeCondition
  have k6 := W.valuationPrimesLeAdd u _ 0 S' hu hg' h0 _ evalIff_6 _ evalAtomInProof
  have frameInProof_6 := W.addBound_25 u _ S' T O hu hg'
  have frameInProof_7 := W.evalNonpos s hτ hn θ hu hd h2 hg hz e
  have := b h₁; have := b h₂; have := b h₃
  linarith

omit hτ hn in
private theorem TightValInvCornerData.relLeValuationSubring {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ} {z} {ω : Fin 7 → ℝ≥0} {γ ρ : ℝ}
    {x y : submoduleInProof_6 (IhCases (Pt uniformOnInProof))} (hu : ∀ f, (valuationSubringInProof.fin (u f)).SubringLamCondition R ∧ 0 ≤ g f)
    (disjointSpan : Pairwise fun f f' => (valuationSubringInProof.fin (u f)).LinearIndependentCondition_2 R (.fin (u f'))) (hz : IntegralIdentityLogCondition R τ z)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hSubringIdentityDistinct : ω ≠ 0) (hValuePos_30 : 0 ≤ γ) (hγ : γ < ∑ f, (valuationSubringInProof.fin (u f)).depth R * g f)
    (matrixAddBoundGt : W.ev s x ∈ W.Tight z) (ty : W.ev s y ∈ W.Tight 0) (cut : W.ev s (.atom (.c ω γ)) ≤ W.ev s y)
    (maximalIdealEqLog : ∀ f, W.ixImpl (u f) (g f * s.N) (W.ev s x) (W.ev s y) ≤ (valuationSubringInProof.fin (u f)).depth R * (g f * s.N) * ρ) :
    RealValuedLattice.rel (W.ev s x) (W.ev s y) ≤
      (∑ f, (valuationSubringInProof.fin (u f)).depth R * g f) / (∑ f, (valuationSubringInProof.fin (u f)).depth R * g f - γ) * ρ := by
  set D := ∑ f, (valuationSubringInProof.fin (u f)).depth R * g f
  have hN := s.valuePos_7
  have hCutEqMin : (W.ev s x ⊔ W.ev s y) ⊓ W.val ⟨0, 0, fun β => ω β.submatrixIdentity, γ * s.N⟩ ≤ W.ev s y := by
    refine le_trans ?_ cut
    rw [W.atomEqEval]; simp only [UltrafilterTendstoAtTopRepData.S, submoduleInProof_6.evalIdentity_23, submoduleInProof_6.evalIdentity_20, submoduleInProof_6.atomIdentity]
    exact le_sup_of_le_left (inf_le_inf_right _ (sup_le (W.evalLeDep_2 s x) (W.evalLeDep_2 s y)))
  have key := W.finLeSum u (fun f => g f * s.N) z ω (γ * s.N) (W.ev s x) (W.ev s y)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 hN.le⟩) disjointSpan hz hω hSubringIdentityDistinct (mul_nonneg hValuePos_30 hN.le) matrixAddBoundGt ty
    ((W.evalLeDep_2 s x).trans (W.depInProof_85 s _)) hCutEqMin
  have hsum : ∑ f, (valuationSubringInProof.fin (u f)).depth R * (g f * s.N) = D * s.N := by
    simp only [D, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
  have hupImpl : ∑ f, W.ixImpl (u f) (g f * s.N) (W.ev s x) (W.ev s y) ≤ D * s.N * ρ := by
    calc _ ≤ ∑ f, (valuationSubringInProof.fin (u f)).depth R * (g f * s.N) * ρ := Finset.sum_le_sum fun f _ => maximalIdealEqLog f
      _ = D * s.N * ρ := by rw [← Finset.sum_mul, hsum]
  rw [hsum] at key
  have hk := key.trans hupImpl
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  exact le_of_mul_le_mul_right (by linarith) hN

end

section CMFieldPropertiesImpl
variable {k : FrameElimCondition} (hk : k.SignTypeAtomData)
include hk
omit hk in
private theorem ackMembership_2 : ackMembership.Nonempty := ⟨0, by simp [ackMembership]⟩
omit hk in
private theorem atomForAllData {z : Pt ℤ} {T : Finset (Fin 7)} (hT : T.Nonempty) {θ : ℝ} (h : 0 ≤ θ) :
    (submoduleInProof_6.atom (IhCases.t z T θ)).ForAllDataInProof IhCases.SubringLamCondition := ⟨hT, h⟩
private theorem forAllDataFinCases : (k.h (V := Pt ℤ)).ForAllDataInProof IhCases.SubringLamCondition :=
  ⟨fun l => by fin_cases l <;> simp [FrameElimCondition.expIdentity_19], ⟨4, by norm_num [FrameElimCondition.expIdentity_19]⟩, hk.θ.le⟩
private theorem forAllData_24 (v : Fin 3) (e : ℕ) : (k.a v e).ForAllDataInProof IhCases.SubringLamCondition := by
  simp only [FrameElimCondition.a, submoduleInProof_6.forAllData, List.mem_map]
  refine ⟨atomForAllData ackMembership_2 (by linarith [hk.θ]), ?_⟩
  rintro _ ⟨z, -, rfl⟩; exact atomForAllData ackMembership_2 (by linarith [hk.θ])
private theorem forAllData_16 (v : Fin 3) : (k.d v).ForAllDataInProof IhCases.SubringLamCondition := by
  simp only [FrameElimCondition.d, submoduleInProof_6.forAllData, List.mem_map]
  refine ⟨atomForAllData Finset.univ_nonempty (by linarith [hk.θ]), ?_⟩
  rintro _ ⟨z, -, rfl⟩; exact atomForAllData Finset.univ_nonempty (by linarith [hk.θ])
private theorem forAllData_12 : k.k₁.ForAllDataInProof IhCases.SubringLamCondition := by
  simp only [FrameElimCondition.k₁, submoduleInProof_6.forAllData, List.mem_map, Finset.mem_toList]
  refine ⟨⟨forAllDataFinCases hk, fun l => by fin_cases l <;> simp [FrameElimCondition.w₁, hk.hZeroGe.2, hk.signType_3.2], ⟨1, by simpa [FrameElimCondition.w₁] using hk.signType_3.1.le⟩,
    hk.γ₁⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have := (Finset.mem_filter.1 hq).2
  exact ⟨forAllData_24 hk _ _, atomForAllData (Finset.singleton_nonempty 6) (by linarith [hk.θ])⟩
private theorem forAllData_20 : k.k₂.ForAllDataInProof IhCases.SubringLamCondition := by
  simp only [FrameElimCondition.k₂, submoduleInProof_6.forAllData, List.mem_map]
  refine ⟨⟨forAllDataFinCases hk, fun l => by fin_cases l <;> simp [FrameElimCondition.w₂, hk.hZeroGe.2, hk.signType_3.2], ⟨1, by simpa [FrameElimCondition.w₂] using hk.signType_3.1.le⟩,
    hk.γ₂.1⟩, ?_⟩
  rintro _ ⟨v, -, rfl⟩
  exact ⟨⟨forAllData_12 hk, forAllData_16 hk v⟩, atomForAllData (Finset.singleton_nonempty 6) (by linarith [hk.θ, hk.γ₂.1, hk.γ₂.2])⟩
private theorem valuePos_2 (l : Fin 7) : 0 < k.τ l := by
  have := hk.hZeroGe.1; have := hk.signType_3.1
  fin_cases l <;> simp [FrameElimCondition.τ] <;> first | assumption | exact lt_trans (by norm_num : (0 : ℝ≥0) < 1 / 2) ‹_›
omit hk in
private theorem expIdentitySignTypeEq : (k.τ 6 : ℝ) = 3 / 2 := by norm_num [FrameElimCondition.τ]
omit hk in
private theorem expIdentityNeZero : FrameElimCondition.expIdentity_19 ≠ 0 := fun h => by simpa [FrameElimCondition.expIdentity_19] using congrFun h 4
private theorem valueNeZero_576 : k.w₁ ≠ 0 := fun h => by
  have := hk.signType_3.1; have h1 := congrFun h 1; simp [FrameElimCondition.w₁] at h1; simp [h1] at this
private theorem valueNeZero_619 : k.w₂ ≠ 0 := fun h => by
  have := hk.signType_3.1; have h1 := congrFun h 1; simp [FrameElimCondition.w₂] at h1; simp [h1] at this

end CMFieldPropertiesImpl

section UnivGcdCondition
variable {τ : Fin 7 → ℝ≥0} (W : TightValInvCornerData X R τ) (s : UltrafilterTendstoAtTopRepData) (k : FrameElimCondition)

private theorem TightValInvCornerData.atomLeTypes : W.ev s k.h ⊔ W.ev s (.atom (.c k.w₁ k.γ₁)) ≤ W.ev s (up _ k.k₁) ∧ ∀ q ∈ k.types,
    W.ev s (up _ (k.a q.1 q.2)) ⊓ W.ev s (up _ (FrameElimCondition.o (k.g q.2 + 4 * k.θ))) ≤ W.ev s (up _ k.k₁) := by
  have := W.submoduleBound_101 s (k.h ⊔ .atom (.c k.w₁ k.γ₁))
    (k.types.toList.map fun q => k.a q.1 q.2 ⊓ FrameElimCondition.o (k.g q.2 + 4 * k.θ))
  refine ⟨by have h1 := this.1; rw [TightValInvCornerData.aevalIdentitySubmoduleEq] at h1; exact h1, fun q hq => ?_⟩
  have := this.2 _ (List.mem_map.2 ⟨q, Finset.mem_toList.2 hq, rfl⟩)
  rwa [TightValInvCornerData.aevalIdentitySubmoduleEq_2] at this

private theorem TightValInvCornerData.atomLeAdd : W.ev s k.h ⊔ W.ev s (.atom (.c k.w₂ k.γ₂)) ≤ W.ev s (up _ k.k₂) ∧ ∀ v ∈ [(1 : Fin 3), 2],
    W.ev s (up _ (k.k₁ ⊓ k.d v)) ⊓ W.ev s (up _ (FrameElimCondition.o (k.g₂ + 2 * k.θ))) ≤ W.ev s (up _ k.k₂) := by
  have := W.submoduleBound_101 s (k.h ⊔ .atom (.c k.w₂ k.γ₂))
    ([(1 : Fin 3), 2].map fun v => k.k₁ ⊓ k.d v ⊓ FrameElimCondition.o (k.g₂ + 2 * k.θ))
  refine ⟨by have h1 := this.1; rw [TightValInvCornerData.aevalIdentitySubmoduleEq] at h1; exact h1, fun v hvImpl => ?_⟩
  have := this.2 _ (List.mem_map.2 ⟨v, hvImpl, rfl⟩)
  rwa [TightValInvCornerData.aevalIdentitySubmoduleEq_2] at this

end UnivGcdCondition

private theorem FinValuationSubringDepthAtomData.addBound_29 (h : notInPrime R δ a b c) {r₀ : ℕ} (F : FinValuationSubringDepthAtomData R r₀ a b c) (f : F.ι) (i : ℕ) :
    0 < F.u f i ∧ F.u f i ≤ c i := by
  have key : ∀ v : Fin 3, 0 < ![a, b, c] v i ∧ ![a, b, c] v i ≤ c i := by
    have := h.pos i; have := h.add i
    intro v; fin_cases v <;> simp <;> omega
  obtain ⟨hp, hle⟩ := key (F.v f)
  rw [F.eq f i] at hp hle
  have he := (F.he f).1
  have hu : 0 < F.u f i := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_pow (by omega), zero_mul] at hp; omega
  have hu' : 0 < F.u' f i := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hp; omega
  refine ⟨hu, le_trans ?_ hle⟩
  calc F.u f i ≤ F.u f i ^ F.e f := Nat.le_self_pow (by omega) _
    _ ≤ _ := Nat.le_mul_of_pos_right _ hu'

variable (h : notInPrime R δ a b c) {k : FrameElimCondition} (hk : k.SignTypeAtomData) (ha : (valuationSubringInProof.fin a).depth R < k.hZeroGe) (F : FinValuationSubringDepthAtomData R k.r₀ a b c)
  (hn : 0 < R.n) (W : TightValInvCornerData X R k.τ)
include h hk ha hn

theorem relBound_55 (hγ : k.γ₁ < ∑ f, (valuationSubringInProof.fin (F.u f)).depth R * k.g (F.e f)) : ∃ C ≥ 0, ∀ (s : UltrafilterTendstoAtTopRepData) (r : ℝ), 0 ≤ r →
    (∀ q ∈ k.mvPolynomialLeCard F, RealValuedLattice.rel (W.ev s q.1) (W.ev s q.2) ≤ r) →
    RealValuedLattice.rel (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤ C * r := by
  have hτ := valuePos_2 hk
  obtain ⟨h₁, -, hf, -⟩ := toSubmoduleInProof_6 h hk ha F
  set g' : F.ι → ℝ := fun f => max (k.g (F.e f)) 0
  set D := ∑ f, (valuationSubringInProof.fin (F.u f)).depth R * g' f
  have hD : k.γ₁ < D := hγ.trans_le (Finset.sum_le_sum fun f _ =>
    mul_le_mul_of_nonneg_left (le_max_left _ _) (F.ok f).2.le)
  have := hk.γ₁
  refine ⟨D / (D - k.γ₁) * 3, mul_nonneg (div_nonneg (by linarith) (by linarith)) (by norm_num),
    fun s r _ hq => ?_⟩
  have maximalIdealEqLog : ∀ f, W.ixImpl (F.u f) (g' f * s.N) (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤
      (valuationSubringInProof.fin (F.u f)).depth R * (g' f * s.N) * (2 * r + r) := by
    intro f
    rcases lt_or_ge 0 (k.g (F.e f)) with hg | hg
    · rw [show g' f = k.g (F.e f) from max_eq_left hg.le]
      have hp : ∀ q ∈ k.submoduleInProof_289 F f, RealValuedLattice.rel (W.ev s q.1) (W.ev s q.2) ≤ r := fun q hq' => hq q (by
        simp only [FrameElimCondition.mvPolynomialLeCard, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter]
        exact .inl (.inl ⟨f, ⟨Finset.mem_univ _, hg⟩, hq'⟩))
      have hDepPos_3 := (h.valuationSubringIdentity_7 (FinValuationSubringDepthAtomData.addBound_29 h F f)).2.2.1
      have hmem : (F.v f, F.e f) ∈ k.types := by simp [FrameElimCondition.types, (F.he f).1, (F.he f).2, hg]
      refine W.surjectiveIffValuation s hτ hn (3 * k.θ + k.θ) (F.ok f).1 (F.ok f).2 (by rw [expIdentitySignTypeEq]; linarith) hg.le (hf f) rfl
        (S' := W.ev s (.atom (.t (valuationSubringValuation a b (F.u f) (F.u' f)) ackMembership (3 * k.θ + k.θ)))) (H := W.ev s k.h)
        (P := W.ev s (up _ (k.a (F.v f) (F.e f))))
        (W.atomMemTight_2 s hτ hn (hf f) ackMembership_2 _) (W.atomMemTight s hτ hn (hf f) expIdentityNeZero _)
        (W.tightMembership s hτ hn (forAllData_24 hk _ _)) ?_
        (hp (.atom (.t (valuationSubringValuation a b (F.u f) (F.u' f)) ackMembership (3 * k.θ + k.θ)), up _ (k.a (F.v f) (F.e f))) (by simp [FrameElimCondition.submoduleInProof_289]))
        (hp (.atom (.t (valuationSubringValuation a b (F.u f) (F.u' f)) ackMembership (3 * k.θ + k.θ)),
          .atom (.t (valuationSubringValuation a b (F.u f) (F.u' f)) {6} (3 * k.θ + k.θ))) (by simp [FrameElimCondition.submoduleInProof_289]))
        (le_sup_left.trans (W.atomLeTypes s k).1) ?_
      · simpa only [TightValInvCornerData.submoduleEvalIdentityEq] using
          hp (k.S₁ a b, .atom (.t (valuationSubringValuation a b (F.u f) (F.u' f)) ackMembership (3 * k.θ + k.θ)) ⊔ k.h) (by simp [FrameElimCondition.submoduleInProof_289])
      · rw [show k.g (F.e f) + (3 * k.θ + k.θ) = k.g (F.e f) + 4 * k.θ by ring]
        have h4 := (W.atomLeTypes s k).2 (F.v f, F.e f) hmem
        exact h4
    · rw [show g' f = 0 from max_eq_right hg]; simpa using W.finBound_2 (F.u f) 0 (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) (F.ok f).1 le_rfl
  have hω : ∀ l, k.w₁ l = k.τ l ∨ k.w₁ l = 0 ∧ z₁ a b l = 0 := by
    intro l; fin_cases l <;> simp [FrameElimCondition.w₁, FrameElimCondition.τ, z₁]
  have := W.relLeValuationSubring s (u := F.u) (g := g') (fun f => ⟨(F.ok f).1, le_max_right _ _⟩) F.disjointSpan h₁ hω (valueNeZero_576 hk) hk.γ₁
    hD (W.atomMemTight_2 s hτ hn h₁ ackMembership_2 _) (W.tightMembership s hτ hn (forAllData_12 hk))
    (le_sup_right.trans (W.atomLeTypes s k).1) maximalIdealEqLog
  calc _ ≤ _ := this
    _ = _ := by ring

theorem relBound_56 {C : ℝ} (hC : 0 ≤ C) : ∃ C' ≥ 0, ∀ (s : UltrafilterTendstoAtTopRepData) (r : ℝ), 0 ≤ r →
    (∀ q ∈ k.mvPolynomialLeCard F, RealValuedLattice.rel (W.ev s q.1) (W.ev s q.2) ≤ r) →
    RealValuedLattice.rel (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤ C * r →
    RealValuedLattice.rel (W.ev s (k.algebraMapMemEval a b).1) (W.ev s (k.algebraMapMemEval a b).2) ≤ C' * r := by
  have hτ := valuePos_2 hk
  obtain ⟨-, h₂, -, hvImpl⟩ := toSubmoduleInProof_6 h hk ha F
  obtain ⟨hSubring_13, subringInProof_56, dbImpl, supportEqUpdate, uniqInProof_6⟩ := h.maximalIdealEqLog
  have hMatrixBound_11 := hk.γ₂
  have hg₂ : 0 ≤ k.g₂ := hMatrixBound_11.1.trans hMatrixBound_11.2.le
  refine ⟨k.g₂ / (k.g₂ - k.γ₂) * (4 + C), mul_nonneg (div_nonneg hg₂ (by linarith)) (by linarith),
    fun s r _ hq honeImpl => ?_⟩
  have infinitePlaceNormEmbeddingEqEq_2 : ∀ v ∈ [(1 : Fin 3), 2], (valuationSubringInProof.fin (![a, b, c] v)).SubringLamCondition R → (valuationSubringInProof.fin (![a, b, c] v)).depth R = 1 / 2 →
      W.ixImpl (![a, b, c] v) (k.g₂ * s.N) (W.ev s (k.S₂ a b)) (W.ev s (up _ k.k₂)) ≤
        (valuationSubringInProof.fin (![a, b, c] v)).depth R * (k.g₂ * s.N) * (2 * r + (r + C * r + r)) := by
    intro v hv' hu hd
    have hp : ∀ q ∈ k.submoduleInProof_316 a b c v, RealValuedLattice.rel (W.ev s q.1) (W.ev s q.2) ≤ r := fun q hq' => hq q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl <;> simp [FrameElimCondition.mvPolynomialLeCard, hq'])
    set tendstoGtAtTop_2 : submoduleInProof_6 (IhCases (Pt uniformOnInProof)) := .atom (.t (toSubmoduleInProof a b (![a, b, c] v)) Finset.univ (k.θ + k.θ))
    set T := W.ev s tendstoGtAtTop_2
    have hK₁ : RealValuedLattice.rel T (W.ev s (up _ k.k₁)) ≤ r + C * r := by
      have q2Impl : RealValuedLattice.rel T (W.ev s (k.S₁ a b) ⊔ W.ev s k.h) ≤ r := by
        have := hp (tendstoGtAtTop_2, .atom (.t (z₁ a b) ackMembership (k.θ + k.θ + k.θ)) ⊔ k.h) (by simp [tendstoGtAtTop_2, FrameElimCondition.submoduleInProof_316])
        rwa [TightValInvCornerData.submoduleEvalIdentityEq, show k.θ + k.θ + k.θ = 3 * k.θ by ring] at this
      have hh : RealValuedLattice.rel (W.ev s k.h) (W.ev s (up _ k.k₁)) = 0 :=
        RealValuedLattice.relEqZero (le_sup_left.trans (W.atomLeTypes s k).1)
      linarith [RealValuedLattice.relBound_2 T (W.ev s (k.S₁ a b) ⊔ W.ev s k.h) (W.ev s (up _ k.k₁)),
        RealValuedLattice.relBound_13 (W.ev s (k.S₁ a b)) (W.ev s k.h) (W.ev s (up _ k.k₁))]
    refine W.surjectiveIffValuation s hτ hn (k.θ + k.θ) hu (by rw [hd]; norm_num) (by rw [expIdentitySignTypeEq, hd]; norm_num) hg₂ (hvImpl v) rfl
      (S' := T) (H := W.ev s k.h) (P := W.ev s (up _ (k.k₁ ⊓ k.d v)))
      (W.atomMemTight_2 s hτ hn (hvImpl v) Finset.univ_nonempty _) (W.atomMemTight s hτ hn (hvImpl v) expIdentityNeZero _)
      (W.tightMembership s hτ hn ⟨forAllData_12 hk, forAllData_16 hk v⟩) ?_ ?_
      (hp (tendstoGtAtTop_2, .atom (.t (toSubmoduleInProof a b (![a, b, c] v)) {6} (k.θ + k.θ))) (by simp [tendstoGtAtTop_2, FrameElimCondition.submoduleInProof_316]))
      (le_sup_left.trans (W.atomLeAdd s k).1) ?_
    · simpa only [TightValInvCornerData.submoduleEvalIdentityEq] using hp (k.S₂ a b, tendstoGtAtTop_2 ⊔ k.h) (by simp [tendstoGtAtTop_2, FrameElimCondition.submoduleInProof_316])
    · rw [TightValInvCornerData.aevalIdentitySubmoduleEq_2]
      linarith [RealValuedLattice.relBound_14 T (W.ev s (up _ k.k₁)) (W.ev s (up _ (k.d v))),
        hp (tendstoGtAtTop_2, up _ (k.d v)) (by simp [tendstoGtAtTop_2, FrameElimCondition.submoduleInProof_316])]
    · rw [show k.g₂ + (k.θ + k.θ) = k.g₂ + 2 * k.θ by ring]
      exact (W.atomLeAdd s k).2 v hv'
  let u : Fin 2 → ℕ → ℕ := ![b, c]
  have hD : ∑ f, (valuationSubringInProof.fin (u f)).depth R * k.g₂ = k.g₂ := by
    simp [Fin.sum_univ_two, u, dbImpl, supportEqUpdate]; ring
  have disjointSpan : Pairwise fun f f' : Fin 2 => (valuationSubringInProof.fin (u f)).LinearIndependentCondition_2 R (.fin (u f')) := by
    have hValuationSubringIdentity_3 : (valuationSubringInProof.fin c).LinearIndependentCondition_2 R (.fin b) := by simp only [valuationSubringInProof.LinearIndependentCondition_2] at uniqInProof_6 ⊢; exact uniqInProof_6.mono fun i h => h.symm
    intro f f' hNeInProof; fin_cases f <;> fin_cases f' <;> simp_all [u]
  have hω : ∀ l, k.w₂ l = k.τ l ∨ k.w₂ l = 0 ∧ z₂ a b l = 0 := by
    intro l; fin_cases l <;> simp [FrameElimCondition.w₂, FrameElimCondition.τ, z₂]
  have maximalIdealEqLog : ∀ f, W.ixImpl (u f) (k.g₂ * s.N) (W.ev s (k.S₂ a b)) (W.ev s (up _ k.k₂)) ≤
      (valuationSubringInProof.fin (u f)).depth R * (k.g₂ * s.N) * (2 * r + (r + C * r + r)) := by
    intro f; fin_cases f
    · exact infinitePlaceNormEmbeddingEqEq_2 1 (by simp) hSubring_13 dbImpl
    · exact infinitePlaceNormEmbeddingEqEq_2 2 (by simp) subringInProof_56 supportEqUpdate
  have := W.relLeValuationSubring s (u := u) (g := fun _ => k.g₂) (fun f => ⟨by fin_cases f <;> assumption, hg₂⟩) disjointSpan h₂ hω
    (valueNeZero_619 hk) hMatrixBound_11.1 (by rw [hD]; exact hMatrixBound_11.2) (W.atomMemTight_2 s hτ hn h₂ Finset.univ_nonempty _)
    (W.tightMembership s hτ hn (forAllData_20 hk)) (le_sup_right.trans (W.atomLeAdd s k).1) maximalIdealEqLog
  rw [hD] at this
  calc _ ≤ _ := this
    _ = _ := by ring

end ArithmeticProofFramework.PrimePowerModules
