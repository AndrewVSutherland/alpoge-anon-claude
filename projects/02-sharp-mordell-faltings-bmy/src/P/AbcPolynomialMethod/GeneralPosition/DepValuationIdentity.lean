import P.AbcPolynomialMethod.GeneralPosition.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.GeneralPosition.DepDepIdentity

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (ResidueGaussianGeometry)

private theorem evalIdentity_133 {α L : Type} [Lattice L] {f g : α → L} {x : submoduleInProof_6 α} (h : x.ForAllDataInProof fun a => f a = g a) :
    x.eval f = x.eval g := by
  induction x with
  | atom a => exact h
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih h.1) (ih' h.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih h.1) (ih' h.2)

section UltrafilterTendstoAtTopRepData
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

private def ArithmeticAllDegreesFormCondition_99 {V : Type} [Zero V] (x : G.DepTightData dep V) : Prop := x.y = 0 ∧ x.s ≤ x.t

omit [Fintype ι] in
private theorem depInProof_102 {V : Type} [Zero V] (s : UltrafilterTendstoAtTopRepData) (β : G.FamElimInrDepNilData dep) : (G.UltrafilterTendstoAtTopRepData.depInProof_7 dep s (V := V) β).ForAllDataInProof ArithmeticAllDegreesFormCondition_99 :=
  ⟨⟨rfl, le_rfl⟩, ⟨rfl, fun _ => zero_le⟩⟩

private theorem depInProof_64 {V : Type} [Zero V] (s : UltrafilterTendstoAtTopRepData) : (G.UltrafilterTendstoAtTopRepData.M dep s (V := V)).ForAllDataInProof ArithmeticAllDegreesFormCondition_99 := by
  unfold G.UltrafilterTendstoAtTopRepData.M
  split
  · exact ⟨rfl, le_rfl⟩
  · refine (submoduleInProof_6.submoduleIffForAllData _ _ _).2 ⟨depInProof_102 s _, fun x hx => ?_⟩
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
    exact depInProof_102 s β

private theorem depInProof_57 {V : Type} [Zero V] (s : UltrafilterTendstoAtTopRepData) : (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := V)).ForAllDataInProof ArithmeticAllDegreesFormCondition_99 := by
  refine ⟨depInProof_64 s, (submoduleInProof_6.forAllData _ _ _).2 ⟨⟨rfl, fun _ => zero_le⟩, fun x hx => ?_⟩⟩
  obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨rfl, le_rfl⟩

private theorem depInProof_113 {V V' : Type} [Zero V] [Zero V'] (s : UltrafilterTendstoAtTopRepData) :
    (G.UltrafilterTendstoAtTopRepData.M dep s (V := V)).map (G.DepTightData.map fun _ => (0 : V')) = G.UltrafilterTendstoAtTopRepData.M dep s (V := V') := by
  unfold G.UltrafilterTendstoAtTopRepData.M
  rcases h : (Finset.univ : Finset (G.FamElimInrDepNilData dep)).toList with _ | ⟨β, l⟩
  · rfl
  · simp only [submoduleInProof_6.map, submoduleInProof_6.submoduleIdentity_52, List.map_map]
    rfl

private theorem depInProof_112 {V V' : Type} [Zero V] [Zero V'] (s : UltrafilterTendstoAtTopRepData) :
    (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := V)).map (G.DepTightData.map fun _ => (0 : V')) = G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := V') := by
  unfold G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries
  show submoduleInProof_6.accCard _ (submoduleInProof_6.inf _ _) = submoduleInProof_6.inf _ _
  rw [submoduleInProof_6.accCard]
  congr 1
  · exact depInProof_113 s
  · rw [submoduleInProof_6.submoduleIdentity_34, List.map_map]
    rfl

private theorem depInProof_130 {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : UltrafilterTendstoAtTopRepData) (f : G.DepTightData dep V → L)
    (g : G.DepTightData dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.UltrafilterTendstoAtTopRepData.M dep s (V := V)).eval f = (G.UltrafilterTendstoAtTopRepData.M dep s (V := V')).eval g := by
  rw [← depInProof_113 (V := V) (V' := V') s, submoduleInProof_6.evalIdentity_17]
  refine evalIdentity_133 (submoduleInProof_6.ForAllDataInProof.mono (fun x hx => ?_) (depInProof_64 s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e

private theorem depInProof_120 {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : UltrafilterTendstoAtTopRepData) (f : G.DepTightData dep V → L)
    (g : G.DepTightData dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := V)).eval f = (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := V')).eval g := by
  rw [← depInProof_112 (V := V) (V' := V') s, submoduleInProof_6.evalIdentity_17]
  refine evalIdentity_133 (submoduleInProof_6.ForAllDataInProof.mono (fun x hx => ?_) (depInProof_57 s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e
end UltrafilterTendstoAtTopRepData

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [DecidableEq ι] in
private theorem zIdentity_14 {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (w : G.matrixInProof_2 dep → M) :
    G.finrankIdentity dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.finrankIdentity]

omit [Fintype ι] in
private theorem matrixEqOne_46 : Matrix.of (valuationDistinct_6 dep p) = 1 := by
  ext α l
  by_cases h : α = l
  · subst h
    simp [valuationDistinct_6]
  · simp [valuationDistinct_6, h, Ne.symm h]

private theorem linearIndependentUpdate {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] {v : ι → V} (hvImpl : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at hvImpl ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k, u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k = i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := hvImpl _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := hvImpl _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk

private theorem updateRowInProof {A σ : Type} [Fintype σ] [DecidableEq σ] {M : Matrix σ A (WittVectorSubfieldCarrier p)}
    (h : OrthonormalCondition M) {α γ : σ} (hNeInProof : α ≠ γ) (χ : WittVectorSubfieldCarrier p) : OrthonormalCondition (M.updateRow α (M α + χ • M γ)) := by
  unfold OrthonormalCondition at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact linearIndependentUpdate h hNeInProof _

private theorem matrixValuationDistinct_2 : OrthonormalCondition (Matrix.of (valuationDistinct_6 dep p)) := by
  unfold OrthonormalCondition
  have e : (fun α l => (Matrix.of (valuationDistinct_6 dep p) α l).coeff 0) = fun α => Pi.basisFun (ResidueGeometry.PrimeFieldClosure p) (G.matrixInProof_2 dep) α := by
    funext α l
    by_cases h : l = α
    · subst h
      simp [valuationDistinct_6]
    · simp [valuationDistinct_6, h]
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

private def zMemRange (z : ι → WittVectorSubfieldCarrier p) (S : Finset (G.FamElimInrDepNilData dep)) : G.matrixInProof_2 dep → G.matrixInProof_2 dep → WittVectorSubfieldCarrier p := fun α =>
  if α.2 = false ∧ α.1 ∈ S then valuationDistinct_6 dep p α + z (G.FamElimInrDepNilData.submatrixIdentity α.1) • valuationDistinct_6 dep p (α.1, true)
  else valuationDistinct_6 dep p α

omit [Fintype ι] in
private theorem depEqValuationDistinct (z : ι → WittVectorSubfieldCarrier p) : zMemRange z (∅ : Finset (G.FamElimInrDepNilData dep)) = valuationDistinct_6 dep p := by
  funext α
  simp [zMemRange]

private theorem univEqFinrankIdentity (z : ι → WittVectorSubfieldCarrier p) : zMemRange z (Finset.univ : Finset (G.FamElimInrDepNilData dep)) = G.finrankIdentity dep z (valuationDistinct_6 dep p) := by
  funext ⟨β, b⟩
  cases b <;> simp [zMemRange, G.finrankIdentity]

omit [Fintype ι] in
private theorem matrixIdentity_1224 (z : ι → WittVectorSubfieldCarrier p) {S : Finset (G.FamElimInrDepNilData dep)} {β : G.FamElimInrDepNilData dep} (hβ : β ∉ S) :
    Matrix.of (zMemRange z (insert β S)) = (Matrix.of (zMemRange z S)).updateRow (β, false)
      (Matrix.of (zMemRange z S) (β, false) + ((p : WittVectorSubfieldCarrier p) ^ 0 * z (G.FamElimInrDepNilData.submatrixIdentity β)) • Matrix.of (zMemRange z S) (β, true)) := by
  ext ⟨β', b⟩ l
  by_cases h : (β', b) = (β, false)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [zMemRange, hβ]
  · rw [Matrix.updateRow_ne h]
    cases b
    · have : β' ≠ β := fun e => h (by rw [e])
      simp [zMemRange, this]
    · simp [zMemRange]

variable [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n} {κ : ℝ}

private theorem matrixIdentity_1009 (hξ : BaseSubmoduleZModBotData ζ ξ κ) {E : G.matrixInProof_2 dep → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω)
    (z : ι → WittVectorSubfieldCarrier p) {s t : G.FamElimInrDepNilData dep → ℝ≥0} (hst : s ≤ t) (S : Finset (G.FamElimInrDepNilData dep)) :
    OrthonormalCondition (Matrix.of (zMemRange z S)) ∧
      ξ E (Matrix.of (zMemRange z S)) (G.wt dep s t) = ξ E (Matrix.of (valuationDistinct_6 dep p)) (G.wt dep s t) := by
  induction S using Finset.induction_on with
  | empty => rw [depEqValuationDistinct]; exact ⟨matrixValuationDistinct_2, rfl⟩
  | insert β S hβ ih =>
    rw [matrixIdentity_1224 z hβ]
    have ne : ((β, false) : G.matrixInProof_2 dep) ≠ (β, true) := by simp
    refine ⟨updateRowInProof ih.1 ne _, ?_⟩
    rw [hξ.mvPolynomialDvdAeval E _ _ _ _ 0 _ ne hE ih.1 fun m => ?_, ih.2]
    show ∑ j : Fin n, (if m + 0 ≤ (j : ℕ) then (if (j : ℕ) = G.FamElimInrDepNilData.matrixDep β then s β else 0) else 0) ≤
      ∑ j : Fin n, (if m ≤ (j : ℕ) then (if (j : ℕ) = G.FamElimInrDepNilData.matrixDep β then t β else 0) else 0)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [add_zero]
    split_ifs
    exacts [hst β, le_rfl, le_rfl]
end Frame

section Values
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p}
  {n : ℕ} {ζ : BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n} {κ : ℝ} {E : G.matrixInProof_2 dep → MixedSampleSpace → ZMod (p ^ n)}

private theorem valuationDistinctEqProdGt_2 (hξ : BaseSubmoduleZModBotData ζ ξ κ) (hE : IsUniformLocal fun ω α => E α ω) (σ : ℝ) (a b : G.FamElimInrDepNilData dep → ℝ≥0)
    (e : ℝ) : subInProof_29 ξ E (valuationDistinct_6 dep p) σ ⟨0, a, b, e⟩ = G.prodGt_2 ζ E σ ⟨0, a, b, e⟩ := by
  unfold subInProof_29 G.prodGt_2
  rw [zIdentity_14, zIdentity_14, matrixEqOne_46]
  beta_reduce
  rw [hξ.base E _ hE]

private theorem finrankIdentityEqValuationDistinct (hξ : BaseSubmoduleZModBotData ζ ξ κ) (hE : IsUniformLocal fun ω α => E α ω) (σ : ℝ) (z : ι → WittVectorSubfieldCarrier p)
    {a b : G.FamElimInrDepNilData dep → ℝ≥0} (hab : a ≤ b) (e : ℝ) :
    subInProof_29 ξ E (G.finrankIdentity dep z (valuationDistinct_6 dep p)) σ ⟨0, a, b, e⟩ = subInProof_29 ξ E (valuationDistinct_6 dep p) σ ⟨0, a, b, e⟩ := by
  unfold subInProof_29
  rw [zIdentity_14, zIdentity_14, ← univEqFinrankIdentity]
  beta_reduce
  rw [(matrixIdentity_1009 hξ hE z hab _).2]
end Values

theorem depValuationIdentity : DepPrimeCondition_2 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P hF hC ok z T a hT
  have hξ := hC.matrixNeZero
  have hE := d.valuationIdentity_2
  have hB : Nonempty (G.FamElimInrDepNilData dep) := ⟨hT.choose⟩
  have hMulEqPow_15 : P.ε * P.Δ = P.ε ^ 2 * P.N := by rw [ok.variableChangeEq]; ring
  have hN : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.factorialBound] : 0 < P.ε ^ 2 * P.N) (sq_nonneg _)
  have hε := ok.ε_pos
  have hLamMembership := ok.cartanMatrixPosDef
  have hq : 0 < P.ε * P.A / P.N := by positivity
  set c := √(P.ε * P.A / P.N) with hc
  have ofRealPosDef : 0 < c := Real.sqrt_pos.2 hq
  have hPowEqSqSqrt_6 : c ^ 2 = P.ε * P.A / P.N := Real.sq_sqrt hq.le
  let s : UltrafilterTendstoAtTopRepData := ⟨c, P.ε, ofRealPosDef, hε⟩
  set σ := P.A / c with hσ
  have hDivPosDistinct : σ ≠ 0 := (div_pos hLamMembership ofRealPosDef).ne'
  have hA : P.A = s.A * σ := by
    show P.A = c * (P.A / c)
    field_simp
  have hNsImpl : P.N = s.N * σ := by
    show P.N = P.ε / c * (P.A / c)
    rw [div_mul_div_comm, ← sq, hPowEqSqSqrt_6]
    field_simp
  have hΔ : P.Δ = s.ε * P.N := ok.variableChangeEq
  let x : submoduleInProof_6 (G.DepTightData dep (ι → WittVectorSubfieldCarrier p)) :=
    G.UltrafilterTendstoAtTopRepData.M dep s ⊓ .atom ⟨0, aevalIdentity_3 (aevalEqZero_3 dep T), 0, a / σ⟩ ⊔ G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s
  have SubmoduleCompletionMeasureCondition : (G.UltrafilterTendstoAtTopRepData.M dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subInProof_29 ξ E (valuationDistinct_6 dep p) σ) = d.aMemIntermediateField.M P :=
    (depInProof_130 s (subInProof_29 ξ E (valuationDistinct_6 dep p) σ) (G.prodGt_2 ζ E σ) (valuationDistinctEqProdGt_2 hξ hE σ)).trans (G.AtomsMeasurableSetBiInterTheory.depInProof_25 d hB hA)
  have hEvalIdentity_4 : (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subInProof_29 ξ E (valuationDistinct_6 dep p) σ) = d.aMemIntermediateField.idealMvPowerSeries P :=
    (depInProof_120 s (subInProof_29 ξ E (valuationDistinct_6 dep p) σ) (G.prodGt_2 ζ E σ) (valuationDistinctEqProdGt_2 hξ hE σ)).trans (G.AtomsMeasurableSetBiInterTheory.depInProof_24 d hB hA hNsImpl hΔ)
  have EvalCondition_2 : (G.UltrafilterTendstoAtTopRepData.M dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subInProof_29 ξ E (G.finrankIdentity dep z (valuationDistinct_6 dep p)) σ) = d.aMemIntermediateField.M P := by
    rw [← SubmoduleCompletionMeasureCondition]
    exact evalIdentity_133 (submoduleInProof_6.ForAllDataInProof.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact finrankIdentityEqValuationDistinct hξ hE σ z hab e)
      (depInProof_64 s))
  have hEvalIdentity_37 : (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subInProof_29 ξ E (G.finrankIdentity dep z (valuationDistinct_6 dep p)) σ) = d.aMemIntermediateField.idealMvPowerSeries P := by
    rw [← hEvalIdentity_4]
    exact evalIdentity_133 (submoduleInProof_6.ForAllDataInProof.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact finrankIdentityEqValuationDistinct hξ hE σ z hab e)
      (depInProof_57 s))
  have hFinrankIdentityIdentity : (subInProof_29 ξ E (G.finrankIdentity dep z (valuationDistinct_6 dep p)) σ) ⟨0, aevalIdentity_3 (aevalEqZero_3 dep T), 0, a / σ⟩ = subInProof_105 ξ E z T a := by
    simp only [subInProof_29, subInProof_105, zIdentity_14, div_mul_cancel₀ a hDivPosDistinct, mul_one]
  have hValuationDistinctEqAevalIdentity : (subInProof_29 ξ E (valuationDistinct_6 dep p) σ) ⟨0, aevalIdentity_3 (aevalEqZero_3 dep T), 0, a / σ⟩ = d.aMemIntermediateField.Y 0 (aevalIdentity_3 (aevalEqZero_3 dep T)) 0 a := by
    rw [valuationDistinctEqProdGt_2 hξ hE σ, G.AtomsMeasurableSetBiInterTheory.mulIdentity_166 d, div_mul_cancel₀ a hDivPosDistinct]
    congr 1
    funext β
    simp
  have frame : OrthonormalCondition (Matrix.of (G.finrankIdentity dep z (valuationDistinct_6 dep p))) := by
    rw [← univEqFinrankIdentity]
    exact (matrixIdentity_1009 hξ hE z (le_refl (0 : G.FamElimInrDepNilData dep → ℝ≥0)) _).1
  have := hF p W n ζ ξ κ σ l dep E (valuationDistinct_6 dep p) E (G.finrankIdentity dep z (valuationDistinct_6 dep p)) x hC hE matrixValuationDistinct_2 hE frame
  simp only [x, submoduleInProof_6.evalIdentity_23, submoduleInProof_6.evalIdentity_20, submoduleInProof_6.atomIdentity, SubmoduleCompletionMeasureCondition, hEvalIdentity_4, EvalCondition_2, hEvalIdentity_37, hFinrankIdentityIdentity, hValuationDistinctEqAevalIdentity] at this
  rw [← FiniteMassSubmoduleSystem.subCardEq, ← FiniteMassSubmoduleSystem.subCardEq]
  exact this.symm

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
