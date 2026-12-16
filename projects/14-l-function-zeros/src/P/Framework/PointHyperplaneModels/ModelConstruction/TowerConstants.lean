module

public import P.Framework.PointHyperplaneModels.ModelConstruction.MatrixEqLinearMap

@[expose] public section

open Filter Topology Module Submodule
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.Top
open RadialMetricAction
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

theorem filterEqIdealInclusion {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteMassSubmoduleSystem.{0} K} {N : FiniteMassSubmoduleSystem.{0} K}
    (U : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, Action (H i) (P i)) : ∃ (B : FiniteMassSubmoduleSystem.ClosedAppSubAppData Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S,
        (B.hom g).app ι (U.idealInclusion S) = U.idealInclusion fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g =>
    (hH g).mono fun i hi => by simp [π, hi]
  obtain ⟨b', hb'⟩ := U.subEqApp fun i => (⟨(b i).toAction, (b i).rank_hom_app⟩ : FiniteMassSubmoduleSystem.ClosedAppSubAppData (H i) (P i))
  refine ⟨⟨⟨fun g => b'.hom (π g), fun ι _ A => ?_, fun g h ι _ A => ?_⟩, fun g => b'.logLeNatAbs (π g)⟩,
    π, hπ, fun g ι _ S => hb' (π g) ι S⟩ <;> obtain ⟨S, rfl⟩ := U.surjectiveComap A <;>
    simp only [hb']
  · exact U.clsIdentity ((hπ 1).mono fun i hi => by
      rw [show π 1 i = 1 from Subtype.ext hi]
      exact (b i).one ι (S i))
  · exact U.clsIdentity (((hπ (g * h)).and ((hπ g).and (hπ h))).mono fun i hi => by
      rw [show π (g * h) i = π g i * π h i from
        Subtype.ext (by rw [Subgroup.coe_mul, hi.1, hi.2.1, hi.2.2])]
      exact (b i).mul _ _ ι (S i))

structure TowerConstantsImpl (O : FamIsClosedIInterData K (eventuallyFixingGL p)) (Q : SubDegLowFlagData O.a) where
  N : ℕ → FiniteMassSubmoduleSystem.{0} K
  c : ∀ n, FiniteMassSubmoduleSystem.LaxHom O.M (N n)
  V' : ∀ n, (N n).F
  filterInProof_3 : ∀ n, FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe (c n) (supportLeUniv Q (A p n)) (V' n)
  Ω : FamIsClosedIInterData K (eventuallyFixingGL p)
  U : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct (hyperfilter ℕ) N Ω.M
  zMod_5 : ∀ g ι [Fintype ι] (S : O.M.Sub ι),
    (U.valueNonnegPolynomialLe c).app ι ((O.a.hom g).app ι S) = (Ω.a.hom g).app ι ((U.valueNonnegPolynomialLe c).app ι S)
  hHyperfilterGt : ∀ g (x : ℕ → O.M.F), (L2Filtration.FilterDistCondition (hyperfilter ℕ) fun n => (c n).mapFiltration (x n) ⊞₂ V' n) →
    Ω.a.smul g (U.mvPolynomialIffHyperfilter fun n => (c n).mapFiltration (x n) ⊞₂ V' n) =
      U.mvPolynomialIffHyperfilter fun n => (c n).mapFiltration (O.a.smul g (x n)) ⊞₂ V' n

variable {O : FamIsClosedIInterData K (eventuallyFixingGL p)} {Q : SubDegLowFlagData O.a}
private theorem signIdentity {s : ℕ → Prop} (h : ∀ᶠ n in atTop, s n) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), s n :=
  hyperfilter_le_cofinite (by rwa [Nat.cofinite_eq_atTop])

theorem existsWittVectorTruncate (hQ : Q.AtTopHQCondition) : Nonempty (TowerConstantsImpl O Q) := by
  let a : ∀ n, Action (adjoinLeSubmodule (A p n)) O.M := fun n => O.a.comp (adjoinLeSubmodule (A p n)).subtype
  have fix : ∀ n (g : adjoinLeSubmodule (A p n)), (a n).smul g (supportLeUniv Q (A p n)) = supportLeUniv Q (A p n) := fun n g => by
    rw [Action.subAppEq, toLinearMapIdentity_3 hQ]
    exact congrArg (supportLeUniv Q) (toLinearMapEqB g.2)
  choose N c V' b hc using fun n =>
    FiniteMassSubmoduleSystem.existsSub O.M (supportLeUniv Q (A p n)) ⟨(a n).toAction, (a n).rank_hom_app⟩ (fix n)
  have mass : ∀ n, (N n).mass = 1 := fun n => (subAppEq_2 (c n)).trans O.one
  obtain ⟨hSubGtHyperfilter, ⟨U⟩⟩ := FiniteMassSubmoduleSystem.subGt (hyperfilter ℕ) N 1 fun n => (mass n).le
  obtain ⟨B, π, hπ, hB⟩ := filterEqIdealInclusion U (fun n => adjoinLeSubmodule (A p n))
    (fun g => signIdentity (gMembership_12 g)) fun n => ⟨(b n).toAction, (b n).logLeNatAbs⟩
  have one : hSubGtHyperfilter.mass = 1 :=
    tendsto_nhds_unique U.tendstoGtLam_4 (tendsto_const_nhds.congr fun n => (mass n).symm)
  let bbImpl : ∀ n, Action (adjoinLeSubmodule (A p n)) (N n) := fun n => ⟨(b n).toAction, (b n).logLeNatAbs⟩
  refine ⟨⟨N, c, V', fun n => (hc n).1, ⟨hSubGtHyperfilter, ⟨B.toAction, B.logLeNatAbs⟩, one⟩, U, fun g ι _ S => ?_,
    fun g x hx => ?_⟩⟩
  · show U.idealInclusion (fun n => (c n).app ι ((O.a.hom g).app ι S)) =
      (B.hom g).app ι (U.idealInclusion fun n => (c n).app ι S)
    rw [hB]
    exact U.clsIdentity ((hπ g).mono fun n hn =>
      (congrArg (fun g' => (c n).app ι ((O.a.hom g').app ι S)) hn.symm).trans
        ((hc n).2.1 (π g n) ι S))
  · refine (U.srcEqLim (b := B) (φ := fun n => (b n).hom (π g n)) (fun n => (b n).coneStep _)
      (hB g Unit) hx).trans ((U.subInProof_35 Unit).limsupCongrMonoEq ((hπ g).mono fun n hn => ?_))
    have e2 := (congrArg (fun g' => (c n).mapFiltration (O.a.smul g' (x n))) hn.symm).trans
      (ZModSubAppLeComapData.zModEq (a := a n) (b := bbImpl n) ⟨c n, (hc n).2.1⟩ (π g n) (x n))
    show (b n).linearMapIff (π g n) ((c n).mapFiltration (x n) ⊞₂ V' n) = _
    rw [FiniteMassSubmoduleSystem.ClosedAppSubAppData.continuousContinuousEq, (hc n).2.2.1]
    exact congrArg (· ⊞₂ V' n) e2.symm

namespace TowerConstantsImpl
variable (T : TowerConstantsImpl O Q)
def d : ZModSubAppLeComapData O.a T.Ω.a := ⟨T.U.valueNonnegPolynomialLe T.c, T.zMod_5⟩
def low (φ : FpDual p) (n : ℕ) : (T.N n).F := (T.c n).mapFiltration (supportLeUniv Q (A p n ⊓ LinearMap.ker φ)) ⊞₂ T.V' n
def H (φ : FpDual p) : T.Ω.M.F := T.U.mvPolynomialIffHyperfilter (T.low φ)
theorem appGtHyperfilterGt (x : O.M.F) : T.d.linearMapIff x = T.U.mvPolynomialIffHyperfilter fun n => (T.c n).mapFiltration x := T.U.appGt T.c x
private theorem hyperfilterGt (x : O.M.F) : L2Filtration.FilterDistCondition (hyperfilter ℕ) fun n => (T.c n).mapFiltration x :=
  FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.ofForallGt T.c x
private theorem matrixEqZero_123 {x y : ∀ n, (T.N n).F} (hx : L2Filtration.FilterDistCondition (hyperfilter ℕ) x)
    (hy : L2Filtration.FilterDistCondition (hyperfilter ℕ) y) (h : ∀ᶠ n in atTop, conePairing (x n) (y n) = 0) :
    conePairing (T.U.mvPolynomialIffHyperfilter x) (T.U.mvPolynomialIffHyperfilter y) = 0 :=
  tendsto_nhds_unique ((T.U.subInProof_35 Unit).tendstoGtLim hx hy)
    (tendsto_const_nhds.congr' ((signIdentity h).mono fun _ e => e.symm))
variable (hQ : Q.AtTopHQCondition) {u v : FpSpace p} {φ ψ : FpDual p}
include hQ
theorem atTopLow_2 (h : φ u ≠ 0) : ∀ᶠ n in atTop, L2Filtration.IsOpposite ((T.c n).mapFiltration (Q.F u)) (T.low φ n) :=
  (vMembership_12 u).mono fun n hn => Top.atTopLow_2 hQ (T.filterInProof_3 n) hn h
theorem hyperfilterLow (h : φ ≠ 0) : L2Filtration.FilterDistCondition (hyperfilter ℕ) (T.low φ) := by
  obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by
    by_contra! e
    exact h (LinearMap.ext e)
  refine .boxLimIdentity (μ := (Q.F u).rankMeasure.map Neg.neg) (signIdentity ((T.atTopLow_2 hQ hu).mono fun n hn => ?_))
  rw [hn.castGtNeSec, (T.c n).matrixEq_2]
theorem topInProof (h : φ u ≠ 0) : L2Filtration.IsOpposite (T.d.linearMapIff (Q.F u)) (T.H φ) := by
  have hφ : φ ≠ 0 := by rintro rfl; exact h rfl
  rw [L2Filtration.IsOpposite, T.appGtHyperfilterGt, H, ← ((T.U.subInProof_35 Unit).limIdentity (hyperfilterGt T _) (T.hyperfilterLow hQ hφ)).2,
    (T.U.subInProof_35 Unit).limsupCongrMonoEq (y := fun _ => L2Filtration.const 0) (signIdentity (T.atTopLow_2 hQ h)),
    ((T.U.subInProof_35 Unit).constIdentity_4 0).2, L2Filtration.constIdentity_2]
theorem matrixIdentity_283 (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    conePairing (T.d.linearMapIff (Q.F u)) (T.d.linearMapIff (Q.F v)) = 0 ∧ conePairing (T.d.linearMapIff (Q.F u)) (T.H ψ) = 0 := by
  have hψ : ψ ≠ 0 := by rintro rfl; exact h₁ rfl
  have ev := ((vMembership_12 u).and (vMembership_12 v)).mono fun n hn =>
    Top.matrixIdentity_283 hQ (T.filterInProof_3 n) hn.1 hn.2 u0 h₀ h₁
  simp only [appGtHyperfilterGt]
  exact ⟨matrixEqZero_123 T (hyperfilterGt T _) (hyperfilterGt T _) (ev.mono fun _ h => h.1),
    matrixEqZero_123 T (hyperfilterGt T _) (T.hyperfilterLow hQ hψ) (ev.mono fun _ h => h.2)⟩
theorem matrixEqLinearMap_3 (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    conePairing (T.H φ) (T.H ψ) = 0 ∧ T.H φ ⊞₂ T.H ψ =
      T.U.mvPolynomialIffHyperfilter fun n =>
        (T.c n).mapFiltration (supportLeUniv Q (A p n ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ T.V' n := by
  have hHyperfilter_2 : φ ≠ 0 := by rintro rfl; exact hφ rfl
  have hHyperfilter : ψ ≠ 0 := by rintro rfl; exact h₁ rfl
  have ev := ((vMembership_12 u).and (vMembership_12 v)).mono fun n hn =>
    Top.matrixEqLinearMap_3 hQ (T.filterInProof_3 n) hn.1 hn.2 hφ h₀ h₁
  refine ⟨matrixEqZero_123 T (T.hyperfilterLow hQ hHyperfilter_2) (T.hyperfilterLow hQ hHyperfilter) (ev.mono fun _ h => h.1), ?_⟩
  rw [H, H, ← ((T.U.subInProof_35 Unit).limIdentity (T.hyperfilterLow hQ hHyperfilter_2) (T.hyperfilterLow hQ hHyperfilter)).2]
  exact (T.U.subInProof_35 Unit).limsupCongrMonoEq (signIdentity (ev.mono fun _ h => h.2))
theorem hyperfilterLowSignIdentityEq (g : eventuallyFixingGL p) (h : φ ≠ 0) : T.Ω.a.smul g (T.H φ) = T.H (toLinearMapOnePoint g φ) := by
  refine (T.hHyperfilterGt g (fun n => supportLeUniv Q (A p n ⊓ LinearMap.ker φ)) (T.hyperfilterLow hQ h)).trans ?_
  refine (T.U.subInProof_35 Unit).limsupCongrMonoEq (signIdentity ((gMembership_12 g).mono fun n hn => ?_))
  have := finiteDimensional_of_le (inf_le_left : A p n ⊓ LinearMap.ker φ ≤ A p n)
  simp only [low]
  rw [toLinearMapIdentity_3 hQ, linearMapIdentity_2 hn]
theorem matrixIdentityTransLeEq (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    T.d.linearMapIff (Q.F u ⊞₂ Q.F v) = T.d.linearMapIff (Q.F u) ⊞₂ T.d.linearMapIff (Q.F v) := by
  have v0 : v ≠ 0 := by rintro rfl; exact h₁ (map_zero ψ)
  have out : u ∉ aevalNeIdeal v := fun hu => by
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hu
    rw [map_smul, smul_eq_mul] at h₀
    rcases mul_eq_zero.1 h₀ with tendstoGtAtTop | e
    exacts [u0 (by rw [tendstoGtAtTop, zero_smul]), h₁ e]
  have step : ∀ n, u ∈ A p n ∧ v ∈ A p n →
      (T.c n).mapFiltration (Q.F u ⊞₂ Q.F v) = (T.c n).mapFiltration (Q.F u) ⊞₂ (T.c n).mapFiltration (Q.F v) := fun n hn => by
    refine L2Filtration.lipschitzWithMatrixEq _ _ _ ((T.filterInProof_3 n).distIdentity_6 ?_)
    have injectiveIdentity : aevalNeIdeal u ≤ A p n := (span_singleton_le_iff_mem _ _).2 hn.1
    have mvPolynomialInProof_9 : aevalNeIdeal v ≤ A p n := (span_singleton_le_iff_mem _ _).2 hn.2
    rw [← finiteDimensionalZModEq_2 hQ v0, ← epsilonSpecIsomorphicEq hQ out, ← finiteDimensionalZModEq_2 hQ u0, matrixIdentity,
      matrixEqFinrank_2 hQ (sup_le injectiveIdentity mvPolynomialInProof_9), matrixIdentity, matrixEqFinrank_2 hQ injectiveIdentity, matrixIdentity, matrixEqFinrank_2 hQ mvPolynomialInProof_9,
      finrankIdentity_9 out, finrank_span_singleton u0, finrank_span_singleton v0]
    push_cast
    ring
  simp only [appGtHyperfilterGt]
  rw [← ((T.U.subInProof_35 Unit).limIdentity (hyperfilterGt T _) (hyperfilterGt T _)).2]
  exact (T.U.subInProof_35 Unit).limsupCongrMonoEq
    (signIdentity (((vMembership_12 u).and (vMembership_12 v)).mono step))
theorem smulEqLowGt : IsPointHyperplaneModel T.Ω.a (fun v => T.d.linearMapIff (Q.F v)) T.H where
  smul_F g v hvImpl := by simp only [← T.d.zModEq, Q.subgroupZMod_4 g v hvImpl]
  smul_H g φ hφ := T.hyperfilterLowSignIdentityEq hQ g hφ.1
  F_smul c d hc := by simp only [Q.smulEq c d hc]
  H_smul c φ hc := by
    simp only [H]
    congr 1
    funext n
    simp only [low, LinearMap.ker_smul φ c hc]
  mean := (matrixAntisymmEq (d := T.d.toLaxHom) (Q.F (e p 0))).trans Q.mean
  antipodal := T.topInProof hQ (by simp)
  conePairing_F_F_eq_zero := (T.matrixIdentity_283 hQ (ψ := coordFunctional p 1) (valueNeZero_3 0) (by simp) (by simp)).1
  conePairing_F_H_eq_zero := (T.matrixIdentity_283 hQ (v := e p 1) (valueNeZero_3 0) (by simp) (by simp)).2
  conePairing_H_H_eq_zero := (T.matrixEqLinearMap_3 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).1
  box_F_add_self_left := by
    have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (coordFunctional p 0) h
    beta_reduce
    rw [← T.matrixIdentityTransLeEq hQ (ψ := coordFunctional p 1 - coordFunctional p 0) ne (by simp) (by simp),
      ← T.matrixIdentityTransLeEq hQ (ψ := coordFunctional p 1) (valueNeZero_3 0) (by simp) (by simp), Q.addIdentity_9]
  box_H_add_self_left := by
    have k : LinearMap.ker (coordFunctional p 1) ⊓ LinearMap.ker (coordFunctional p 0 + coordFunctional p 1) =
        LinearMap.ker (coordFunctional p 1) ⊓ LinearMap.ker (coordFunctional p 0) := by
      ext w
      simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply, finiteDimensionalZModEq]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by simpa [h1] using h2⟩
    rw [(T.matrixEqLinearMap_3 hQ (u := e p 0) (v := e p 1) (φ := coordFunctional p 0 + coordFunctional p 1) (by simp) (by simp)
      (by simp)).2, (T.matrixEqLinearMap_3 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2]
    simp only [inf_assoc, k]
theorem comapBound {n n' : O.M.F} (ho : L2Filtration.IsOpposite n n') (hk : ∀ i, L2Filtration.PairingsCancelOnSteps n n' (Q.F (e p i))) :
    L2Filtration.IsOpposite (T.d.linearMapIff n) (T.d.linearMapIff n') ∧
      ∀ i, L2Filtration.PairingsCancelOnSteps (T.d.linearMapIff n) (T.d.linearMapIff n') (T.H (coordFunctional p i)) := by
  have hHyperfilter_3 : ∀ i m, L2Filtration.IsOpposite ((T.c m).mapFiltration n) ((T.c m).mapFiltration n') ∧
      L2Filtration.PairingsCancelOnSteps ((T.c m).mapFiltration n) ((T.c m).mapFiltration n') (T.low (coordFunctional p i) m) := fun i m =>
    topStep_2 (T.filterInProof_3 m) ho (coordInProof_8 hQ ho hk _)
      (by rw [coordIdentity_7]; exact coordInProof_8 hQ ho hk _)
  have o : L2Filtration.IsOpposite (T.d.linearMapIff n) (T.d.linearMapIff n') := T.U.matrixIdentity_124 T.c (.of_forall fun m => (hHyperfilter_3 0 m).1)
  refine ⟨o, fun i => (L2Filtration.IsOpposite.sEqStep o _).2 ?_⟩
  have hi : coordFunctional p i ≠ 0 := fun z => by simpa using congrArg (· (e p i)) z
  have lim := ((T.U.subInProof_35 Unit).tendstoGtLim (T.hyperfilterLow hQ hi) (hyperfilterGt T n)).add
    ((T.U.subInProof_35 Unit).tendstoGtLim (T.hyperfilterLow hQ hi) (hyperfilterGt T n'))
  rw [appGtHyperfilterGt, appGtHyperfilterGt]
  exact tendsto_nhds_unique lim
    (tendsto_const_nhds.congr fun m => (((hHyperfilter_3 i m).1.sEqStep _).1 (hHyperfilter_3 i m).2).symm)

end TowerConstantsImpl

theorem existsNullCondition_3 (O : FamIsClosedIInterData K (eventuallyFixingGL p)) (Q : SubDegLowFlagData O.a) (hQ : Q.AtTopHQCondition) :
    ∃ (O' : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O'.a) (P : PointHyperplaneModel O'.a),
      (∀ v ≠ 0, P.F v = d.linearMapIff (Q.F v)) ∧
      ∀ G : PointHyperplaneModel O.a, Q.AtTopCondition_3 G →
        ∃ G' : PointHyperplaneModel O'.a, d.NullCondition G G' ∧ PointHyperplaneModel.Compatible G' P := by
  obtain ⟨T⟩ := existsWittVectorTruncate (O := O) hQ
  refine ⟨T.Ω, T.d, (T.smulEqLowGt hQ).toModel, fun v _ => rfl, fun G hG => ?_⟩
  obtain ⟨o, hk⟩ := T.comapBound hQ G.antipodal (eqOrNeFix hG)
  exact ⟨G.map T.d o, ⟨rfl, rfl⟩, PointHyperplaneModel.Compatible.symm
    ⟨(matrixIdentity_36 (d := T.d.toLaxHom) o (eqOrNeFix hG 0)).1, hk 0,
      (matrixIdentity_36 (d := T.d.toLaxHom) o (eqOrNeFix hG 1)).1, hk 1⟩⟩
