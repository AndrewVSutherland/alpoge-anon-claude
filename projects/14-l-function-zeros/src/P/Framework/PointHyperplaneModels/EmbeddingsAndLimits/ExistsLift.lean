module

public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.RangeEqEq
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

section Lift
variable {K : Type} [Field K] {G : Type} [Group G] {M N P : FiniteMassSubmoduleSystem.{0} K}

theorem appIdentity_48 (j : N.toSubmoduleSystem.Hom M.toSubmoduleSystem) (hj : ∀ ι [Fintype ι], Function.Injective (j.app ι))
    (φ : P.toSubmoduleSystem.Hom M.toSubmoduleSystem) (h : ∀ ι [Fintype ι] A, φ.app ι A ∈ Set.range (j.app ι)) :
    ∃ ψ : P.toSubmoduleSystem.Hom N.toSubmoduleSystem, ∀ ι [Fintype ι] A, j.app ι (ψ.app ι A) = φ.app ι A := by
  choose s hs using h
  refine ⟨{ app := fun ι _ =>
              { toFun := s ι, map_sup' := fun A B => hj ι ?_, map_inf' := fun A B => hj ι ?_
                map_top' := hj ι ?_, map_bot' := hj ι ?_ }
            app_map := fun t A => hj _ ?_, app_comap := fun t B => hj _ ?_ }, hs⟩
  iterate 4 simp only [hs, SubmoduleSystem.Hom.appIdentity_3, SubmoduleSystem.Hom.appIdentity, SubmoduleSystem.Hom.appEqTop, SubmoduleSystem.Hom.appEqBot]
  · exact (hs _ _).trans (by rw [φ.app_map, j.app_map]; exact congrArg _ (hs _ A).symm)
  · exact (hs _ _).trans (by rw [φ.app_comap, j.app_comap]; exact congrArg _ (hs _ B).symm)

theorem existsGen_2 (a : Action G M) (𝒰 : Set (M.Sub Unit))
    (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ 𝒰) :
    ∃ (a₀ : Action G (M.gen 𝒰)) (j : SubAppZModLeComapData a₀ a), j.hom = M.genInProof_3 𝒰 := by
  have inj : ∀ ι [Fintype ι], Function.Injective ((M.genInProof_3 𝒰).app ι) :=
    fun ι _ => FiniteMassSubmoduleSystem.appInjective _ (FiniteMassSubmoduleSystem.genApp M 𝒰)
  choose ψ e using fun g => appIdentity_48 (M.genInProof_3 𝒰) inj ((a.hom g).comp (M.genInProof_3 𝒰))
    fun ι _ A => (FiniteMassSubmoduleSystem.rangeIff_4 M 𝒰).2
      (FiniteMassSubmoduleSystem.appMembership_2 (a.rank_hom_app g ι) (h g) ((FiniteMassSubmoduleSystem.rangeIff_4 M 𝒰).1 ⟨A, rfl⟩))
  simp only [SubmoduleSystem.Hom.appIdentity_10] at e
  refine ⟨{ hom := ψ, one := fun ι _ A => inj ι ((e 1 ι A).trans (a.one ι _))
            mul := fun g g' ι _ A => inj ι (by rw [e, a.mul, ← e g', ← e g])
            rank_hom_app := fun g ι _ S => by have := a.rank_hom_app g ι ((M.genInProof_3 𝒰).app ι S); rwa [← e] at this },
    ⟨M.genInProof_3 𝒰, fun ι _ S => FiniteMassSubmoduleSystem.genApp M 𝒰 S, fun g ι _ S => e g ι S⟩, rfl⟩

end Lift

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
  {b : Action (eventuallyFixingGL p) N}
open PointHyperplaneModel

theorem PointHyperplaneModel.exists_liftImpl (j : SubAppZModLeComapData b a) (X : PointHyperplaneModel a) (hF : ∀ v ≠ 0, X.F v ∈ Set.range j.linearMapIff)
    (hH : ∀ φ, IsNonzeroFinitelySupported p φ → X.H φ ∈ Set.range j.linearMapIff) : ∃ Y : PointHyperplaneModel b, Eqv (Y.topNullCondition j) X := by
  have inj : Function.Injective j.linearMapIff := (isometryCone_2 j.hom (j.logLeNatAbs Unit)).injective
  have box : ∀ x y, j.linearMapIff (x ⊞₂ y) = j.linearMapIff x ⊞₂ j.linearMapIff y := coneIdentity j.hom (j.logLeNatAbs Unit)
  have hMatrixIdentity_82 : ∀ x y, conePairing (j.linearMapIff x) (j.linearMapIff y) = conePairing x y := matrixIdentity_20 j.hom (j.logLeNatAbs Unit)
  have topInProof : ∀ {x y}, L2Filtration.IsOpposite (j.linearMapIff x) (j.linearMapIff y) ↔ L2Filtration.IsOpposite x y := coneInProof_5 j.hom (j.logLeNatAbs Unit)
  have : Nonempty N.F := ⟨0⟩
  let F v := Function.invFun j.linearMapIff (X.F v)
  let H φ := Function.invFun j.linearMapIff (X.H φ)
  have instFintypeInProof : ∀ v ≠ 0, j.linearMapIff (F v) = X.F v := fun v hvImpl => Function.invFun_eq (hF v hvImpl)
  have traceEqMul : ∀ φ, IsNonzeroFinitelySupported p φ → j.linearMapIff (H φ) = X.H φ := fun φ hφ => Function.invFun_eq (hH φ hφ)
  have pairIdentity := instFintypeInProof _ (valueNeZero_3 0)
  have f1 := instFintypeInProof _ (valueNeZero_3 1)
  have h0 := traceEqMul _ (eventuallyGtAtTopMono 0)
  have h1 := traceEqMul _ (eventuallyGtAtTopMono 1)
  have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (coordFunctional p 0) h
  have fin : IsNonzeroFinitelySupported p (coordFunctional p 0 + coordFunctional p 1) := ⟨fun h => by simpa using congrArg (· (e p 0)) h,
    (eventually_ge_atTop 2).mono fun n hn => by simp [show 0 ≠ n by omega, show 1 ≠ n by omega]⟩
  refine ⟨{ F := F, H := H, smul_F := fun g d hd => inj ?_, smul_H := fun g φ hφ => inj ?_
            F_smul := fun c d hc => congrArg (Function.invFun j.linearMapIff) (X.F_smul c d hc)
            H_smul := fun c φ hc => congrArg (Function.invFun j.linearMapIff) (X.H_smul c φ hc)
            mean := ?_, antipodal := topInProof.1 (by rw [pairIdentity, h0]; exact X.antipodal)
            conePairing_F_F_eq_zero := ?_, conePairing_F_H_eq_zero := ?_, conePairing_H_H_eq_zero := ?_, box_F_add_self_left := inj ?_, box_H_add_self_left := inj ?_ }, pairIdentity, h0⟩
  · rw [j.zModEq, instFintypeInProof d hd, X.smul_F g d hd, instFintypeInProof _ ((LinearEquiv.map_ne_zero_iff _).2 hd)]
  · rw [j.zModEq, traceEqMul φ hφ, X.smul_H g φ hφ]
    exact (traceEqMul _ (hφ.toLinearMapOnePoint g)).symm
  · have := X.mean
    rw [← pairIdentity] at this
    exact (coneIdentity_5 j.hom (j.logLeNatAbs Unit) _).symm.trans this
  · rw [← hMatrixIdentity_82, pairIdentity, f1]; exact X.conePairing_F_F_eq_zero
  · rw [← hMatrixIdentity_82, pairIdentity, h1]; exact X.conePairing_F_H_eq_zero
  · rw [← hMatrixIdentity_82, h0, h1]; exact X.conePairing_H_H_eq_zero
  · rw [box, box, instFintypeInProof _ ne, pairIdentity, f1]; exact X.box_F_add_self_left
  · rw [box, box, traceEqMul _ fin, h0, h1]; exact X.box_H_add_self_left

variable {ι : Type}
def finiteDimensionalLeDegree (𝒢 : ι → PointHyperplaneModel a) : Set (M.Sub Unit) :=
  {S | ∃ i t, (∃ v ≠ 0, S = ((𝒢 i).F v).step t) ∨ ∃ φ, IsNonzeroFinitelySupported p φ ∧ S = ((𝒢 i).H φ).step t}

theorem appMembership_3 (𝒢 : ι → PointHyperplaneModel a) (g : eventuallyFixingGL p) :
    ∀ U ∈ finiteDimensionalLeDegree 𝒢, (a.hom g).app Unit U ∈ finiteDimensionalLeDegree 𝒢 := by
  rintro _ ⟨i, t, ⟨v, hvImpl, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · exact ⟨i, t, .inl ⟨g.1 v, (LinearEquiv.map_ne_zero_iff _).2 hvImpl,
      congrArg (fun x : M.F => x.step t) ((𝒢 i).smul_F g v hvImpl)⟩⟩
  · exact ⟨i, t, .inr ⟨_, hφ.toLinearMapOnePoint g, congrArg (fun x : M.F => x.step t) ((𝒢 i).smul_H g φ hφ)⟩⟩

theorem eqvEqUniv (O : FamIsClosedIInterData K (eventuallyFixingGL p)) (𝒢 : ι → PointHyperplaneModel O.a) :
    ∃ (valuationSubringRatFunc_4 : FamIsClosedIInterData K (eventuallyFixingGL p)) (j : SubAppZModLeComapData valuationSubringRatFunc_4.a O.a) (germInProof_17 : ι → PointHyperplaneModel valuationSubringRatFunc_4.a),
      (∀ i, Eqv ((germInProof_17 i).topNullCondition j) (𝒢 i)) ∧
      (∀ S, j.hom.app Unit S ∈ O.M.genClosure (finiteDimensionalLeDegree 𝒢) Unit) ∧
      ∀ κ [Fintype κ], valuationSubringRatFunc_4.M.genClosure {S | j.hom.app Unit S ∈ finiteDimensionalLeDegree 𝒢} κ = Set.univ := by
  obtain ⟨a₀, j, hj⟩ := existsGen_2 O.a (finiteDimensionalLeDegree 𝒢) (appMembership_3 𝒢)
  have range : Set.range (j.hom.app Unit) = O.M.genClosure (finiteDimensionalLeDegree 𝒢) Unit := by
    rw [hj]; exact FiniteMassSubmoduleSystem.rangeIdentity_31
  have lift : ∀ x : O.M.F, (∀ t, x.step t ∈ finiteDimensionalLeDegree 𝒢) → x ∈ Set.range j.linearMapIff := fun x hx =>
    FiniteMassSubmoduleSystem.coneEqY j.hom (j.logLeNatAbs Unit) fun t => range ▸ FiniteMassSubmoduleSystem.sMembership_3 (.gen (hx t))
  choose germInProof_17 hMemUnionLeftGt using fun i => PointHyperplaneModel.exists_liftImpl j (𝒢 i)
    (fun v hvImpl => lift _ fun t => ⟨i, t, .inl ⟨v, hvImpl, rfl⟩⟩)
    fun φ hφ => lift _ fun t => ⟨i, t, .inr ⟨φ, hφ, rfl⟩⟩
  refine ⟨⟨O.M.gen (finiteDimensionalLeDegree 𝒢), a₀, (subAppEq_2 j.valueNonnegPolynomialLe.toLaxHom).symm.trans O.one⟩, j, germInProof_17, hMemUnionLeftGt,
    fun S => range ▸ ⟨S, rfl⟩, fun κ _ => ?_⟩
  rw [hj]
  exact FiniteMassSubmoduleSystem.genEqUniv_2

theorem submoduleSystem_19 {α : Type*} {l : Filter α} {𝒰 : Set (M.Sub Unit)} {𝒱 : α → Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∀ᶠ n in l, U ∈ 𝒱 n) {κ : Type} [Fintype κ] {B : M.Sub κ} (hB : SubmoduleSystem.GeneratedBy 𝒰 κ B) :
    ∀ᶠ n in l, SubmoduleSystem.GeneratedBy (𝒱 n) κ B := by
  induction hB with
  | gen hU => exact (h _ hU).mono fun n hn => .gen hn
  | bot => exact Eventually.of_forall fun n => .bot _
  | inf _ _ a b => exact (a.and b).mono fun n hn => hn.1.inf hn.2
  | sup _ _ a b => exact (a.and b).mono fun n hn => hn.1.sup hn.2
  | map t _ a => exact a.mono fun n hn => hn.map t
  | comap t _ a => exact a.mono fun n hn => hn.comap t

variable {𝒢 : ι → PointHyperplaneModel a} {Y : PointHyperplaneModel a} (h : ∀ i, Compatible (𝒢 i) Y)
include h

theorem atTopInProof_27 : ∀ U ∈ finiteDimensionalLeDegree 𝒢, ∀ᶠ n in atTop, L2Filtration.PairingsCancelAt (Y.f n) (Y.h n) U := by
  rintro _ ⟨i, t, ⟨v, hvImpl, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · filter_upwards [eventually_gt_atTop (v.support.sup id)] with n hn
    refine (h i).impTopSmulEq (eventuallyGtAtTopMono n) (by simp) hvImpl (.inl ?_) t
    by_contra hm
    exact hn.not_ge (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hm))
  · filter_upwards [hφ.2] with n hn
    exact (h i).impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono n) (by simp) hφ (.inl hn) t

theorem fixFix {S : M.Sub Unit} (hS : S ∈ M.genClosure (finiteDimensionalLeDegree 𝒢) Unit)
    (fix : ∀ g, (a.hom g).app Unit S = S) :
    L2Filtration.PairingsCancelAt (Y.f 0) (Y.h 0) S := by
  refine (isClosedInProof_6 (Y.f 0) (Y.h 0)).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  obtain ⟨n, hn⟩ := (submoduleSystem_19 (𝒱 := fun n => {U | L2Filtration.PairingsCancelAt (Y.f n) (Y.h n) U})
    (atTopInProof_27 h) hB).exists
  have powEqMul_2 := FiniteMassSubmoduleSystem.subIffClosureSubset (Y.valueEqZero_32 (eventuallyGtAtTopMono n) (by simp)) (Y.normIdentity (valueNeZero_3 n))
    (fun U hU => hU) (FiniteMassSubmoduleSystem.sMembership_3 hn)
  set g := subgroupZMod_5 p 0 n
  have f : a.smul g (Y.f n) = Y.f 0 := by rw [Y.smul_F g _ (valueNeZero_3 n)]; simp [g, subgroupZMod_5]
  have f' : a.smul g (Y.h n) = Y.h 0 := by
    rw [Y.smul_H g _ (eventuallyGtAtTopMono n)]; exact congrArg Y.H (by simp [g, subgroupZMod_5])
  have d := FiniteMassSubmoduleSystem.appSub (a.hom g) (a.rank_hom_app g Unit) S B
  rw [fix g] at d
  refine ⟨L2Filtration.ofLatticeElement ((a.hom g).app Unit B), ?_, ?_⟩
  · show conePairing _ (Y.f 0) + conePairing _ (Y.h 0) = 0
    rw [← f, ← f', ← coneEqApp_2 (a.hom g) (a.rank_hom_app g Unit), Action.smul, matrixIdentity_20, Action.smul, matrixIdentity_20]
    exact powEqMul_2
  · rw [← d, ← L2Filtration.distIdentity_19] at hd
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hd

end ArithmeticProofFramework.ResidueGeometry
