import P.AbcPolynomialMethod.GeneralPosition.ValConditionCondition

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 matrixInProof_7 UltrafilterTendstoAtTopRepData)

namespace AllMapTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem rangeIdentity {l : ι} (hl : 0 < dep l) : ∃ β : FamElimInrDepNilData dep, FamElimInrDepNilData.submatrixIdentity β = l := ⟨⟨(l, 0), hl⟩, rfl⟩

theorem valueNeZero_336 (β : FamElimInrDepNilData dep) : (Pi.single β 1 : FamElimInrDepNilData dep → ℝ≥0) ≠ 0 := by
  intro h
  have := congrFun h β
  simp at this

theorem depNeZero (hd : ∀ l, 0 < dep l) {ω : ι → ℝ≥0} {l : ι} (hl : ω l ≠ 0) :
    (fun β : FamElimInrDepNilData dep => ω (FamElimInrDepNilData.submatrixIdentity β)) ≠ 0 := by
  obtain ⟨β, hβ⟩ := rangeIdentity (dep := dep) (hd l)
  intro h
  have := congrFun h β
  simp only [Pi.zero_apply] at this
  rw [hβ] at this
  exact hl this

theorem univDistinct_3 [Nonempty ι] (hd : ∀ l, 0 < dep l) : (Finset.univ : Finset (FamElimInrDepNilData dep)).toList ≠ [] := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  obtain ⟨β, -⟩ := rangeIdentity (dep := dep) (hd l)
  intro h
  have : β ∈ (Finset.univ : Finset (FamElimInrDepNilData dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  rw [h] at this
  simp at this

theorem depthInProof_9 {R : UltrafilterFilterAtTopUniformOnData} {τ : ι → ℝ≥0} (hτ : ∀ l, 0 < τ l) : NatAbsMinCondition R τ 0 := by
  intro l
  refine ⟨⟨0, Filter.Eventually.of_forall fun i => by simp⟩, ?_⟩
  have e : (fun i => Real.log (max 1 |(((0 : ι → uniformOnInProof) l i : ℤ) : ℝ)|)) = fun _ => 0 := by
    funext i
    simp
  rw [e]
  have e' : R.logHeightLeFinrank_2 (fun _ => (0 : ℝ)) = 0 := by
    simp only [UltrafilterFilterAtTopUniformOnData.logHeightLeFinrank_2, UltrafilterFilterAtTopUniformOnData.mvPolynomialIffHyperfilter, zero_div]
    exact tendsto_const_nhds.limUnder_eq
  rw [e']
  exact_mod_cast hτ l

section All
variable (s : UltrafilterTendstoAtTopRepData) {R : UltrafilterFilterAtTopUniformOnData} {τ : ι → ℝ≥0}

theorem depInProof_64 [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : NatAbsMinCondition R τ 0) :
    (UltrafilterTendstoAtTopRepData.M dep s (V := ι → uniformOnInProof)).ForAllDataInProof fun a => NatAbsMinCondition R τ a.y ∧ a.ElimInrCondition_2 := by
  have hNeInProof := univDistinct_3 (dep := dep) hd
  unfold UltrafilterTendstoAtTopRepData.M
  split
  · rename_i h
    exact absurd h hNeInProof
  · rename_i β l h
    refine (submoduleInProof_6.submoduleIffForAllData _ _ _).2 ⟨⟨⟨h0, Or.inl (valueNeZero_336 _)⟩, h0, Or.inr (valueNeZero_336 _)⟩, ?_⟩
    refine List.forall_mem_map.2 fun β' _ => ?_
    exact ⟨⟨h0, Or.inl (valueNeZero_336 β')⟩, h0, Or.inr (valueNeZero_336 β')⟩

theorem depInProof_57 [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : NatAbsMinCondition R τ 0) :
    (UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := ι → uniformOnInProof)).ForAllDataInProof fun a => NatAbsMinCondition R τ a.y ∧ a.ElimInrCondition_2 := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  refine ⟨depInProof_64 s hd h0, (submoduleInProof_6.forAllData _ _ _).2 ⟨⟨h0, Or.inr ?_⟩, ?_⟩⟩
  · exact depNeZero (ω := 1) (l := l) hd one_ne_zero
  · exact List.forall_mem_map.2 fun β _ => ⟨h0, Or.inl (valueNeZero_336 β)⟩

theorem depGt_7 [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : NatAbsMinCondition R τ 0) {V : Type} {Y : V → ι → uniformOnInProof}
    (hY : ∀ v, NatAbsMinCondition R τ (Y v)) {k : ℕ} {a : IhCases ι V} (ha : a.SubringLamCondition k) :
    (UltrafilterTendstoAtTopRepData.S dep s (pointInProof Y a)).ForAllDataInProof fun a => NatAbsMinCondition R τ a.y ∧ a.ElimInrCondition_2 := by
  cases a with
  | t z T θ =>
    obtain ⟨⟨l, hl⟩, -⟩ := ha
    refine ⟨⟨depInProof_64 s hd h0, hY z, Or.inl ?_⟩, depInProof_57 s hd h0⟩
    exact depNeZero (ω := fun l => if l ∈ T then 1 else 0) (l := l) hd (by simp [hl])
  | c ω γ =>
    obtain ⟨-, ⟨l, hl⟩, -⟩ := ha
    refine ⟨⟨depInProof_64 s hd h0, h0, Or.inr ?_⟩, depInProof_57 s hd h0⟩
    exact depNeZero (l := l) hd (lt_of_lt_of_le one_half_pos hl).ne'

end All

section Map
variable (s : UltrafilterTendstoAtTopRepData) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
include hf

theorem depInProof_66 : (UltrafilterTendstoAtTopRepData.M dep s (V := V)).map (DepTightData.map f) = UltrafilterTendstoAtTopRepData.M dep s := by
  unfold UltrafilterTendstoAtTopRepData.M
  generalize (Finset.univ : Finset (FamElimInrDepNilData dep)).toList = L
  cases L with
  | nil => simp only [submoduleInProof_6.map, submoduleInProof_6.atomIdentity_2, DepTightData.map, hf]
  | cons β l =>
    simp only [submoduleInProof_6.map, submoduleInProof_6.submoduleIdentity_52, List.map_map, Function.comp_def, submoduleInProof_6.accCardIdentity_2, submoduleInProof_6.atomIdentity_2, DepTightData.map,
      UltrafilterTendstoAtTopRepData.depInProof_7, UltrafilterTendstoAtTopRepData.integralIdentity, hf]
    rfl

theorem depInProof_71 : (UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := V)).map (DepTightData.map f) = UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s := by
  have hM := depInProof_66 (dep := dep) s f hf
  simp only [submoduleInProof_6.map] at hM
  simp only [UltrafilterTendstoAtTopRepData.idealMvPowerSeries, submoduleInProof_6.map, submoduleInProof_6.accCardIdentity_2, hM]
  simp only [submoduleInProof_6.submoduleIdentity_34, List.map_map, Function.comp_def, submoduleInProof_6.atomIdentity_2, DepTightData.map, UltrafilterTendstoAtTopRepData.integralIdentity, UltrafilterTendstoAtTopRepData.aevalEqRange, hf]

theorem depIdentity_55 (b : IhCases ι V) : (UltrafilterTendstoAtTopRepData.S dep s b).map (DepTightData.map f) = UltrafilterTendstoAtTopRepData.S dep s (pointInProof f b) := by
  have hM := depInProof_66 (dep := dep) s f hf
  have hO := depInProof_71 (dep := dep) s f hf
  simp only [submoduleInProof_6.map] at hM hO
  cases b with
  | t z T θ =>
    simp only [UltrafilterTendstoAtTopRepData.S, pointInProof, submoduleInProof_6.map, submoduleInProof_6.accCardIdentity_3, submoduleInProof_6.accCardIdentity_2, hM, hO]
    rfl
  | c ω γ =>
    simp only [UltrafilterTendstoAtTopRepData.S, pointInProof, submoduleInProof_6.map, submoduleInProof_6.accCardIdentity_3, submoduleInProof_6.accCardIdentity_2, hM, hO]
    simp only [submoduleInProof_6.atomIdentity_2, DepTightData.map, UltrafilterTendstoAtTopRepData.aevalEqRange, hf]

end Map

theorem depIdentity_84 (s : UltrafilterTendstoAtTopRepData) {U V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) (Y : U → V)
    (x : submoduleInProof_6 (IhCases ι U)) :
    (x.accCard fun a => UltrafilterTendstoAtTopRepData.S dep s (pointInProof Y a)).map (DepTightData.map f) =
      x.accCard fun a => UltrafilterTendstoAtTopRepData.S dep s (pointInProof (fun v => f (Y v)) a) := by
  rw [submoduleInProof_6.map, submoduleInProof_6.accCardIdentity]
  refine congrArg (submoduleInProof_6.accCard · x) (funext fun a => ?_)
  have e : pointInProof (fun v => f (Y v)) a = pointInProof f (pointInProof Y a) := by cases a <;> rfl
  rw [e, ← depIdentity_55 s f hf]
  rfl

theorem isLocalRingIffValuation_3 (i m : ℕ) : residueFieldValuationSubring i m (0 : ι → uniformOnInProof) = 0 := by
  funext l
  simp [residueFieldValuationSubring]

theorem relBound_88 {X : matrixInProof_7} {R : UltrafilterFilterAtTopUniformOnData} {τ : ι → ℝ≥0} (W : MatrixDepTightData dep X R τ) (s : UltrafilterTendstoAtTopRepData) [Nonempty ι]
    (hd : ∀ l, 0 < dep l) (h0 : NatAbsMinCondition R τ 0) {V : Type} {Y : V → ι → uniformOnInProof} (hY : ∀ v, NatAbsMinCondition R τ (Y v)) {k : ℕ}
    {q : submoduleInProof_6 (IhCases ι V) × submoduleInProof_6 (IhCases ι V)} (hq : q.1.ForAllDataInProof (IhCases.SubringLamCondition k) ∧ q.2.ForAllDataInProof (IhCases.SubringLamCondition k)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ p in R.filterPrimes, |RealValuedLattice.rel (W.eval s Y q.1) (W.eval s Y q.2) -
      RealValuedLattice.rel (subInProof_4 s (W.ζ p) (W.E p) (W.σ p) (fun v l => Y v l p.1) q.1)
        (subInProof_4 s (W.ζ p) (W.E p) (W.σ p) (fun v l => Y v l p.1) q.2)| ≤ δ := by
  have hred := W.red (q.1.accCard fun a => UltrafilterTendstoAtTopRepData.S dep s (pointInProof Y a)) (q.2.accCard fun a => UltrafilterTendstoAtTopRepData.S dep s (pointInProof Y a))
    (hq.1.accCard fun _ ha => depGt_7 s hd h0 hY ha) (hq.2.accCard fun _ ha => depGt_7 s hd h0 hY ha)
  filter_upwards [Metric.tendsto_nhds.1 hred δ hδ] with p hp
  rw [depIdentity_84 s _ (isLocalRingIffValuation_3 _ _), depIdentity_84 s _ (isLocalRingIffValuation_3 _ _), Real.dist_eq, abs_sub_comm] at hp
  exact hp.le

end AllMapTheory

open AllMapTheory in
theorem depHalfPos (X : matrixInProof_7) : ArithmeticCondition_145 X := by
  intro hD R ι _ _ dep τ W k V Y 𝒲 η hNeInProof hDepPos_3 hτ hY defaultInProof_2 hη
  have hd : ∀ l, 0 < dep l := fun l => (hDepPos_3 l).1
  have h0 : NatAbsMinCondition R τ 0 := depthInProof_9 hτ
  obtain ⟨s, v₀, σ₀, hv₀, hDepHalfPos⟩ := hD dep R.n k 𝒲 (η / 2) hNeInProof hDepPos_3 defaultInProof_2 (half_pos hη)
  refine ⟨s, ?_⟩
  have hred := (eventually_all_finite 𝒲.finite_toSet).2 fun q hq =>
    relBound_88 W s hd h0 hY (defaultInProof_2 q hq) (mul_pos (half_pos hη) hv₀)
  filter_upwards [hred, W.ex, W.factorialBound.eventually_ge_atTop σ₀, W.small 1] with p hp hex hbig finsuppSingle_53
  obtain ⟨hℓ, aevalInProof_80⟩ := hDepHalfPos p.2 (W.W p.2) (W.ζ p) (W.σ p) (W.E p) (fun v l => Y v l p.1) hex.1 hex.2 hbig
    (by simpa using finsuppSingle_53)
  refine ⟨_, hv₀.trans_le hℓ, fun q hq => ?_⟩
  refine (abs_sub_le _ _ _).trans ((add_le_add (hp q hq) (aevalInProof_80 q hq)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hℓ (half_pos hη).le]
