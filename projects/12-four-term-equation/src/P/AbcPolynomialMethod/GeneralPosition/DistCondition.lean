import P.AbcPolynomialMethod.GeneralPosition.ValConditionCondition

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 matrixInProof_7 UltrafilterTendstoAtTopRepData)

namespace FixPairwiseIffGetElemTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def DistCondition {A : Type} [Zero A] (x : DepTightData dep A) : Prop := x.y = 0 ∧ x.s ≤ x.t ∧ x.ElimInrCondition_2

section Fix
variable (s : UltrafilterTendstoAtTopRepData) {A : Type} [Zero A]

theorem distConditionIntegralIdentity (β : FamElimInrDepNilData dep) (α : ℝ) : DistCondition (UltrafilterTendstoAtTopRepData.integralIdentity dep β α : DepTightData dep A) :=
  ⟨rfl, le_rfl, .inl (by simp [UltrafilterTendstoAtTopRepData.integralIdentity])⟩

theorem depSubmodule_6 (β : FamElimInrDepNilData dep) : (UltrafilterTendstoAtTopRepData.depInProof_7 dep s β : submoduleInProof_6 (DepTightData dep A)).ForAllDataInProof DistCondition :=
  ⟨distConditionIntegralIdentity .., rfl, by simp [Pi.le_def], .inr (by simp)⟩

theorem distConditionDep {ω : ι → ℝ≥0} {l : ι} (hl : ω l ≠ 0) (hd : 0 < dep l) (γ : ℝ) :
    DistCondition (UltrafilterTendstoAtTopRepData.aevalEqRange dep s ω γ : DepTightData dep A) := by
  exact ⟨rfl, by simp [UltrafilterTendstoAtTopRepData.aevalEqRange, Pi.le_def], .inr fun e => hl (congrFun e ⟨(l, 0), hd⟩ :)⟩

theorem depSubmodule_5 (β₀ : FamElimInrDepNilData dep) : (UltrafilterTendstoAtTopRepData.M dep s : submoduleInProof_6 (DepTightData dep A)).ForAllDataInProof DistCondition := by
  have hm := Finset.mem_toList.2 (Finset.mem_univ β₀)
  unfold Arithmetic.G.UltrafilterTendstoAtTopRepData.M
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · exact (submoduleInProof_6.submoduleIffForAllData ..).2 ⟨depSubmodule_6 .., List.forall_mem_map.2 fun _ _ => depSubmodule_6 ..⟩

theorem depSubmodule_4 (β₀ : FamElimInrDepNilData dep) : (UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s : submoduleInProof_6 (DepTightData dep A)).ForAllDataInProof DistCondition :=
  ⟨depSubmodule_5 s β₀, (submoduleInProof_6.forAllData ..).2 ⟨distConditionDep s (l := FamElimInrDepNilData.submatrixIdentity β₀) (by simp) (Nat.lt_of_le_of_lt (Nat.zero_le _) β₀.2) 1,
    List.forall_mem_map.2 fun _ _ => distConditionIntegralIdentity ..⟩⟩
end Fix

theorem valuationSubringFin_2 {R : UltrafilterFilterAtTopUniformOnData} {u v : ℕ → ℕ} (h : (valuationSubringInProof.fin u).LinearIndependentCondition_2 R (.fin v)) : (valuationSubringInProof.fin v).LinearIndependentCondition_2 R (.fin u) := by
  show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (v i) (u i)
  exact (show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i) from h).mono fun _ hc => hc.symm

theorem sumIdentity_561 {α : Type} (F : α → ℝ) : ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    show ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sumIdentity_561 F l]; simp

section PairMemDomUpperData
variable {X : matrixInProof_7} {R : UltrafilterFilterAtTopUniformOnData} {τ : ι → ℝ≥0} (W : MatrixDepTightData dep X R τ) (s : UltrafilterTendstoAtTopRepData)

theorem optionEquivLeftEqAeval {V : Type} (Y : V → ι → uniformOnInProof) (x : submoduleInProof_6 (IhCases ι V)) :
    W.eval s Y x = x.eval fun a => W.eval s Y (.atom a) := submoduleInProof_6.evalIdentity_8 _ _ _

theorem evalEqDep {V : Type} (Y : V → ι → uniformOnInProof) (z : V) (T : Finset ι) (θ : ℝ) :
    W.eval s Y (.atom (.t z T θ)) = (UltrafilterTendstoAtTopRepData.M dep s (V := ι → uniformOnInProof)).eval W.val ⊓
      W.val (UltrafilterTendstoAtTopRepData.isOpenMemTarget dep s (Y z) T θ) ⊔ (UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := ι → uniformOnInProof)).eval W.val := rfl

theorem evalLeDep_2 {V : Type} (Y : V → ι → uniformOnInProof) (x : submoduleInProof_6 (IhCases ι V)) :
    W.eval s Y x ≤ (UltrafilterTendstoAtTopRepData.M dep s (V := ι → uniformOnInProof)).eval W.val := by
  induction x with
  | atom a => cases a <;> exact sup_le inf_le_left inf_le_left
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem depInProof_96 (β : FamElimInrDepNilData dep) :
    (UltrafilterTendstoAtTopRepData.M dep s (V := ι → uniformOnInProof)).eval W.val ≤ W.val ⟨0, 0, Pi.single β 1, 0⟩ := by
  have hm := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold Arithmetic.G.UltrafilterTendstoAtTopRepData.M
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · rename_i β' l h
    rw [h] at hm
    have key := (submoduleInProof_6.submoduleIffEval_2 W.val).1
      (le_refl ((submoduleInProof_6.submoduleInProof_118 (UltrafilterTendstoAtTopRepData.depInProof_7 dep s β') (l.map (UltrafilterTendstoAtTopRepData.depInProof_7 dep s))).eval W.val))
    rcases List.mem_cons.1 hm with rfl | hl
    · exact key.1.trans inf_le_right
    · exact (key.2 _ (List.mem_map_of_mem hl)).trans inf_le_right

theorem depInProof_85 (t : FamElimInrDepNilData dep → ℝ≥0) : (UltrafilterTendstoAtTopRepData.M dep s (V := ι → uniformOnInProof)).eval W.val ≤ W.val ⟨0, 0, t, 0⟩ :=
  W.corner t _ fun β => depInProof_96 W s β

theorem evalMemTight {z} (hz : NatAbsMinCondition R τ z) {x : submoduleInProof_6 (DepTightData dep (ι → uniformOnInProof))} (hx : x.ForAllDataInProof DistCondition) :
    x.eval W.val ∈ W.Tight z := by
  refine submoduleInProof_6.ForAllDataInProof.evalBoundInProof_2 _ (W.hTightMembership_2 z hz) (W.hTightMembership z hz) (hx.mono ?_)
  rintro ⟨y, σ, t, β⟩ ⟨rfl, hst, hp⟩
  rw [← W.val_inv z σ t β hz hst]
  exact W.valuationPrimesMembership ⟨z, σ, t, β⟩ hz hp

theorem depInProof_125 {z : ι → uniformOnInProof} {T : Finset ι} {l : ι} (hl : l ∈ T) (hd : 0 < dep l) (θ : ℝ) :
    (UltrafilterTendstoAtTopRepData.isOpenMemTarget dep s z T θ).ElimInrCondition_2 :=
  .inl fun e => by
    have h1 : (if l ∈ T then (1 : ℝ≥0) else 0) = 0 := congrFun e ⟨(l, 0), hd⟩
    rw [if_pos hl] at h1
    exact one_ne_zero h1

theorem depMemTight {z : ι → uniformOnInProof} (hz : NatAbsMinCondition R τ z) {T : Finset ι} {l : ι} (hl : l ∈ T) (hd : 0 < dep l) (θ : ℝ) :
    W.val (UltrafilterTendstoAtTopRepData.isOpenMemTarget dep s z T θ) ∈ W.Tight z :=
  W.valuationPrimesMembership _ hz (depInProof_125 s hl hd θ)

section toLexInProof
variable {W} {u : ℕ → ℕ} {g : ℝ} (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hg : 0 ≤ g)
include hu hg

theorem valueNonpos_22 {S S' : W.𝔏} (h : S ≤ S') : W.ixImpl u g S S' ≤ 0 := by
  simpa only [RealValuedLattice.relEqZero h, mul_zero] using W.finBound_2 u g S S' hu hg

theorem addBoundValueNonposLe {S₁ S₂ : W.𝔏} (h : S₁ ≤ S₂) (S' : W.𝔏) : W.ixImpl u g S₁ S' ≤ W.ixImpl u g S₂ S' := by
  linarith [W.addBound_25 u g S₁ S₂ S' hu hg, valueNonpos_22 hu hg h]

theorem addBoundValueNonposLe_2 (S : W.𝔏) {S₁ S₂ : W.𝔏} (h : S₁ ≤ S₂) : W.ixImpl u g S S₂ ≤ W.ixImpl u g S S₁ := by
  linarith [W.addBound_25 u g S S₁ S₂ hu hg, valueNonpos_22 hu hg h]
end toLexInProof

theorem evalNonpos {V : Type} (Y : V → ι → uniformOnInProof) (z o : V) {ϖ : ι} (hDepPos_3 : dep ϖ = 1) (β₀ : FamElimInrDepNilData dep)
    (h0 : NatAbsMinCondition R τ 0) (ho : Y o = 0) {u : ℕ → ℕ} {g : ℝ} (θ : ℝ) (hu : (valuationSubringInProof.fin u).SubringLamCondition R)
    (hd : 0 < (valuationSubringInProof.fin u).depth R) (h2 : 2 * (valuationSubringInProof.fin u).depth R < τ ϖ) (hg : 0 ≤ g) (hz : NatAbsMinCondition R τ (Y z))
    (e : Y z ϖ = coeffEqSupport u) :
    W.ixImpl u (g * s.N) (W.eval s Y (.atom (.t z {ϖ} θ))) (W.eval s Y (.atom (.t o {ϖ} (g + θ)))) ≤ 0 := by
  have hG : 0 ≤ g * s.N := mul_nonneg hg s.valuePos_7.le
  have hϖ : 0 < dep ϖ := by omega
  have hMemSingletonSelfIdentity_3 : ϖ ∈ ({ϖ} : Finset ι) := Finset.mem_singleton_self ϖ
  have steps : W.ixImpl u (g * s.N) (W.val (UltrafilterTendstoAtTopRepData.isOpenMemTarget dep s (Y z) {ϖ} θ))
      (W.val (UltrafilterTendstoAtTopRepData.isOpenMemTarget dep s 0 {ϖ} (g + θ))) ≤ 0 := by
    have := W.con u (g * s.N) (Y z) (fun β => if FamElimInrDepNilData.submatrixIdentity β ∈ ({ϖ} : Finset ι) then 1 else 0)
      ((eighthPowerGapRatio dep {ϖ} : ℝ) * s.A - θ * s.N) ϖ hDepPos_3 hu hd h2 hG hz e fun β => by simp only [Finset.mem_singleton]
    rwa [show (eighthPowerGapRatio dep {ϖ} : ℝ) * s.A - θ * s.N - g * s.N = eighthPowerGapRatio dep {ϖ} * s.A - (g + θ) * s.N by ring] at this
  rw [evalEqDep W s, evalEqDep W s, ho]
  have lamGt_4 : ∀ {w}, NatAbsMinCondition R τ w → (UltrafilterTendstoAtTopRepData.M dep s (V := ι → uniformOnInProof)).eval W.val ∈ W.Tight w :=
    fun hw => evalMemTight W hw (depSubmodule_5 s β₀)
  have evalAtomInProof : ∀ {w}, NatAbsMinCondition R τ w → (UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := ι → uniformOnInProof)).eval W.val ∈ W.Tight w :=
    fun hw => evalMemTight W hw (depSubmodule_4 s β₀)
  set M := (UltrafilterTendstoAtTopRepData.M dep s (V := ι → uniformOnInProof)).eval W.val
  set O := (UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := ι → uniformOnInProof)).eval W.val
  set depInProof_176 := W.val (UltrafilterTendstoAtTopRepData.isOpenMemTarget dep s (Y z) {ϖ} θ)
  set Y' := W.val (UltrafilterTendstoAtTopRepData.isOpenMemTarget dep s 0 {ϖ} (g + θ))
  have split := W.valuationPrimesLeAdd_2 u _ (Y z) (M ⊓ Y' ⊔ O) hu hG hz (M ⊓ depInProof_176)
    (W.hTightMembership _ hz _ (lamGt_4 hz) _ (depMemTight W s hz hMemSingletonSelfIdentity_3 hϖ θ)) O (evalAtomInProof hz)
  have meet := W.valuationPrimesLeAdd u _ 0 (M ⊓ depInProof_176) hu hG h0 M (lamGt_4 h0) Y' (depMemTight W s h0 hMemSingletonSelfIdentity_3 hϖ _)
  linarith [valueNonpos_22 hu hG (le_sup_right : O ≤ M ⊓ Y' ⊔ O), valueNonpos_22 hu hG (inf_le_left : M ⊓ depInProof_176 ≤ M),
    addBoundValueNonposLe_2 hu hG (M ⊓ depInProof_176) (le_sup_left : M ⊓ Y' ≤ M ⊓ Y' ⊔ O),
    addBoundValueNonposLe hu hG (inf_le_right : M ⊓ depInProof_176 ≤ depInProof_176) Y']

theorem surjectiveIffValuation {V : Type} (Y : V → ι → uniformOnInProof) (z o : V) {ϖ : ι} (hDepPos_3 : dep ϖ = 1) (β₀ : FamElimInrDepNilData dep)
    (h0 : NatAbsMinCondition R τ 0) (ho : Y o = 0) {u : ℕ → ℕ} {g : ℝ} (θ : ℝ) (hu : (valuationSubringInProof.fin u).SubringLamCondition R)
    (hd : 0 < (valuationSubringInProof.fin u).depth R) (h2 : 2 * (valuationSubringInProof.fin u).depth R < τ ϖ) (hg : 0 ≤ g) (hz : NatAbsMinCondition R τ (Y z))
    (e : Y z ϖ = coeffEqSupport u) {S P K : W.𝔏} (evalIff_6 : P ∈ W.Tight 0)
    (evalAtomInProof : W.eval s Y (.atom (.t o {ϖ} (g + θ))) ∈ W.Tight 0)
    (ConeCondition : P ⊓ W.eval s Y (.atom (.t o {ϖ} (g + θ))) ≤ K) :
    W.ixImpl u (g * s.N) S K ≤
      (valuationSubringInProof.fin u).depth R * (g * s.N) * (RealValuedLattice.rel S P + RealValuedLattice.rel S (W.eval s Y (.atom (.t z {ϖ} θ)))) := by
  have hG : 0 ≤ g * s.N := mul_nonneg hg s.valuePos_7.le
  have con := evalNonpos W s Y z o hDepPos_3 β₀ h0 ho θ hu hd h2 hg hz e
  linarith [addBoundValueNonposLe_2 hu hG S ConeCondition, W.valuationPrimesLeAdd u _ 0 S hu hG h0 P evalIff_6 _ evalAtomInProof, W.finBound_2 u _ S P hu hG,
    W.addBound_25 u _ S (W.eval s Y (.atom (.t z {ϖ} θ))) (W.eval s Y (.atom (.t o {ϖ} (g + θ)))) hu hG,
    W.finBound_2 u _ S (W.eval s Y (.atom (.t z {ϖ} θ))) hu hG]
end PairMemDomUpperData
end FixPairwiseIffGetElemTheory

theorem depSmall (X : matrixInProof_7) : DepSmallCondition X := by
  intro R ι _ _ dep τ W s k V Y o small r hNeInProof hDepPos_3 hτ hadm hY0Impl finsuppSingle_53 hS hK hω hplImpl hAevalEqPow
  have hDependsOnIdentity : ∀ l, 0 < dep l := fun l => (hDepPos_3 l).1
  obtain ⟨l₀⟩ := hNeInProof
  have β₀ : FamElimInrDepNilData dep := ⟨(l₀, 0), hDependsOnIdentity l₀⟩
  have h0 : NatAbsMinCondition R τ 0 := by rw [← hY0Impl]; exact hadm o
  have hN := s.valuePos_7
  have hEvalEqBy : ∀ a : IhCases ι V, a.SubringLamCondition k → a.subalgebraInProof small → W.eval s Y (.atom a) ∈ W.Tight 0 := by
    rintro (⟨v, T, θ⟩ | ⟨ω, γ⟩) ok hinImpl
    · obtain ⟨⟨l, hl⟩, -, -⟩ := ok
      rw [FixPairwiseIffGetElemTheory.evalEqDep W s]
      exact W.hTightMembership_2 0 h0 _ (W.hTightMembership 0 h0 _ (FixPairwiseIffGetElemTheory.evalMemTight W h0 (FixPairwiseIffGetElemTheory.depSubmodule_5 s β₀)) _
        (W.valuationPrimesMembership_2 (UltrafilterTendstoAtTopRepData.isOpenMemTarget dep s (Y v) T θ) (finsuppSingle_53 v hinImpl) (FixPairwiseIffGetElemTheory.depInProof_125 s hl (hDependsOnIdentity l) θ))) _
        (FixPairwiseIffGetElemTheory.evalMemTight W h0 (FixPairwiseIffGetElemTheory.depSubmodule_4 s β₀))
    · obtain ⟨-, ⟨l, hl⟩, -, -⟩ := ok
      have hAlgebraMapNeZero : ω l ≠ 0 := fun e => by rw [e] at hl; norm_num at hl
      exact FixPairwiseIffGetElemTheory.evalMemTight W h0 (x := UltrafilterTendstoAtTopRepData.S dep s (pointInProof Y (.c ω γ)))
        ⟨⟨FixPairwiseIffGetElemTheory.depSubmodule_5 s β₀, FixPairwiseIffGetElemTheory.distConditionDep s hAlgebraMapNeZero (hDependsOnIdentity l) γ⟩, FixPairwiseIffGetElemTheory.depSubmodule_4 s β₀⟩
  have rangeIdentity_4 : ∀ x : submoduleInProof_6 (IhCases ι V), x.ForAllDataInProof (fun a => a.SubringLamCondition k ∧ a.subalgebraInProof small) → W.eval s Y x ∈ W.Tight 0 :=
    fun x hx => by
      rw [FixPairwiseIffGetElemTheory.optionEquivLeftEqAeval W s Y x]
      exact submoduleInProof_6.ForAllDataInProof.evalBoundInProof_2 _ (W.hTightMembership_2 0 h0) (W.hTightMembership 0 h0) (hx.mono fun a ha => hEvalEqBy a ha.1 ha.2)
  obtain ⟨hKc, hKLeL⟩ := (submoduleInProof_6.forAllData _ _ _).1 hK
  obtain ⟨-, ⟨hTight, hPiTensorProduct⟩, hValueNonneg_24, -⟩ := hKc.1
  have hSubringIdentityDistinct : r.ω ≠ 0 := fun e => by rw [e] at hPiTensorProduct; norm_num at hPiTensorProduct
  obtain ⟨⟨locInProof_64, hLogBound_42⟩, -, -⟩ := hS
  have hz := hadm r.z
  have mvPowerSeries_4 : W.eval s Y r.S ∈ W.Tight (Y r.z) := by
    show W.eval s Y (.atom (.t r.z r.T r.θ)) ∈ _
    rw [FixPairwiseIffGetElemTheory.evalEqDep W s]
    exact W.hTightMembership_2 _ hz _ (W.hTightMembership _ hz _ (FixPairwiseIffGetElemTheory.evalMemTight W hz (FixPairwiseIffGetElemTheory.depSubmodule_5 s β₀)) _
      (FixPairwiseIffGetElemTheory.depMemTight W s hz hLogBound_42 (hDependsOnIdentity locInProof_64) _)) _ (FixPairwiseIffGetElemTheory.evalMemTight W hz (FixPairwiseIffGetElemTheory.depSubmodule_4 s β₀))
  have hsup := (submoduleInProof_6.submoduleIffEval (fun a => W.eval s Y (.atom a)) (x₀ := submoduleInProof_6.atom (IhCases.c r.ω r.γ))
    (l := r.pl.map fun f => f.P ⊓ submoduleInProof_6.atom (IhCases.t o {f.ϖ} (f.g + r.θ)))
    (b := (r.K o).eval fun a => W.eval s Y (.atom a))).1 le_rfl
  have hc : W.eval s Y (.atom (.c r.ω r.γ)) ≤ W.eval s Y (r.K o) := by
    rw [FixPairwiseIffGetElemTheory.optionEquivLeftEqAeval W s Y (r.K o)]
    exact hsup.1
  have hEvalBound_2 : (W.eval s Y r.S ⊔ W.eval s Y (r.K o)) ⊓ W.val ⟨0, 0, fun β => r.ω (FamElimInrDepNilData.submatrixIdentity β), r.γ * s.N⟩ ≤
      W.eval s Y (r.K o) :=
    ((inf_le_inf_right _ (sup_le (FixPairwiseIffGetElemTheory.evalLeDep_2 W s Y _) (FixPairwiseIffGetElemTheory.evalLeDep_2 W s Y _))).trans
      (le_sup_left : _ ≤ W.eval s Y (.atom (.c r.ω r.γ)))).trans hc
  have disjointSpan : Pairwise fun f f' : Fin r.pl.length =>
      (valuationSubringInProof.fin (toNatInProof_3 Y r.z r.pl[f].ϖ)).LinearIndependentCondition_2 R (.fin (toNatInProof_3 Y r.z r.pl[f'].ϖ)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_getElem.1 hAevalEqPow i j i.2 j.2 h
    · exact FixPairwiseIffGetElemTheory.valuationSubringFin_2 (List.pairwise_iff_getElem.1 hAevalEqPow j i j.2 i.2 h)
  have L := W.finLeSum (κ := Fin r.pl.length) (fun f => toNatInProof_3 Y r.z r.pl[f].ϖ)
    (fun f => r.pl[f].g * s.N) (Y r.z) r.ω (r.γ * s.N) (W.eval s Y r.S) (W.eval s Y (r.K o))
    (fun f => ⟨(hplImpl _ (List.getElem_mem f.2)).2.2.2.1, mul_nonneg (hplImpl _ (List.getElem_mem f.2)).2.1 hN.le⟩)
    disjointSpan hz hω hSubringIdentityDistinct (mul_nonneg hValueNonneg_24 hN.le) mvPowerSeries_4 (rangeIdentity_4 _ hK)
    ((FixPairwiseIffGetElemTheory.evalLeDep_2 W s Y _).trans (FixPairwiseIffGetElemTheory.depInProof_85 W s _)) hEvalBound_2
  have maximalIdealEqLog : ∀ f : Fin r.pl.length, W.ixImpl (toNatInProof_3 Y r.z r.pl[f].ϖ) (r.pl[f].g * s.N) (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (valuationSubringInProof.fin (toNatInProof_3 Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) *
        (RealValuedLattice.rel (W.eval s Y r.S) (W.eval s Y r.pl[f].P) +
          RealValuedLattice.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {r.pl[f].ϖ} r.θ)))) := by
    intro f
    have mem : r.pl[f] ∈ r.pl := List.getElem_mem f.2
    obtain ⟨hd1Impl, hg, hpos, hok, hTendstoIdentity_8, h2⟩ := hplImpl _ mem
    have hMulIdentity_11 := hKLeL _ (List.mem_map_of_mem mem)
    have e : Y r.z r.pl[f].ϖ = coeffEqSupport (toNatInProof_3 Y r.z r.pl[f].ϖ) :=
      funext fun i => (Int.toNat_of_nonneg (hpos i).le).symm
    have ConeCondition : W.eval s Y r.pl[f].P ⊓ W.eval s Y (.atom (.t o {r.pl[f].ϖ} (r.pl[f].g + r.θ))) ≤ W.eval s Y (r.K o) := by
      rw [FixPairwiseIffGetElemTheory.optionEquivLeftEqAeval W s Y r.pl[f].P, FixPairwiseIffGetElemTheory.optionEquivLeftEqAeval W s Y (r.K o)]
      exact hsup.2 _ (List.mem_map_of_mem mem)
    exact FixPairwiseIffGetElemTheory.surjectiveIffValuation W s Y r.z o hd1Impl β₀ h0 hY0Impl r.θ hok hTendstoIdentity_8 h2 hg hz e (rangeIdentity_4 _ hMulIdentity_11.1) (rangeIdentity_4 _ hMulIdentity_11.2) ConeCondition
  have L2 := L.trans (Finset.sum_le_sum fun f _ => maximalIdealEqLog f)
  have e1 : ∑ f : Fin r.pl.length, (valuationSubringInProof.fin (toNatInProof_3 Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) =
      (r.pl.map fun f => (valuationSubringInProof.fin (toNatInProof_3 Y r.z f.ϖ)).depth R * f.g).sum * s.N := by
    rw [← FixPairwiseIffGetElemTheory.sumIdentity_561 (fun f => (valuationSubringInProof.fin (toNatInProof_3 Y r.z f.ϖ)).depth R * f.g) r.pl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  have e2 : ∑ f : Fin r.pl.length, (valuationSubringInProof.fin (toNatInProof_3 Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) *
        (RealValuedLattice.rel (W.eval s Y r.S) (W.eval s Y r.pl[f].P) +
          RealValuedLattice.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {r.pl[f].ϖ} r.θ)))) =
      (r.pl.map fun f => (valuationSubringInProof.fin (toNatInProof_3 Y r.z f.ϖ)).depth R * f.g *
        (RealValuedLattice.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          RealValuedLattice.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N := by
    rw [← FixPairwiseIffGetElemTheory.sumIdentity_561 (fun f => (valuationSubringInProof.fin (toNatInProof_3 Y r.z f.ϖ)).depth R * f.g *
        (RealValuedLattice.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          RealValuedLattice.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))) r.pl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [e1, e2] at L2
  refine le_of_mul_le_mul_right ?_ hN
  linarith

end Arithmetic.G
