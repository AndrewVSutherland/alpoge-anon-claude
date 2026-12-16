module

public import P.WittLinearExtension.DenseCores.SpanRangeSubgroupZMod

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SubfieldMassUltrafilterLowData
export _root_.ArithmeticProofFramework.ResidueGeometry.DirectionalUltralimit (stepEq)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SubfieldMassUltrafilterLowData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory (SubfieldMatrixConditionElimTagData Tag MatrixCondition_17 appMatrix_2 eventuallyGtAtTopMono addIdentityZMod)
export _root_.ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory (iffNeEqSmulEqZero subInProof_85)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory.Tag
export _root_.ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory.Tag (move)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory.Tag
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (finsuppLapplyIdentity_2 eventuallyGtAtTopMono submoduleSystemSub_7)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory

open RadialMetricAction IsCompleteCAT0 FiniteMassSubmoduleSystem Submodule

section tagInProof_12

variable {K : Type} [Field K] {N : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subSubmoduleSystemGt (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K) (x y : ι → N.F)
    (α : ι → ℝ) : subInProof_85 t (fun i => if c i then x i else y i) α =
      subInProof_85 (fun k i => if c i then t k i else 0) x α ⊔
        subInProof_85 (fun k i => if c i then 0 else t k i) y α := by
  simp only [subInProof_85, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  split_ifs <;> simp only [SubmoduleSystem.Sub.columnImage] <;>
    rw [show Matrix.of (fun _ _ => (0 : K)) = (0 : Matrix κ Unit K) by ext; rfl,
      SubmoduleSystem.Sub.matrixEqBot] <;> simp

theorem appCone_2 (ψ : N.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hψ : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), rank (M := N) (ψ.app ι S) = rank S) {a b : N.F}
    (o : L2Filtration.IsOpposite a b) (ha : mapFiltration ψ (hψ Unit) a = a) {x y x' y' : ι → N.F}
    (hx : ∀ i, mapFiltration ψ (hψ Unit) (x i) = x' i) (hy : ∀ i, mapFiltration ψ (hψ Unit) (y i) = y' i)
    (k : ∀ i, L2Filtration.PairingsCancelOnSteps a b (x i) ∧ L2Filtration.PairingsCancelOnSteps a b (y i))
    (k' : ∀ i, L2Filtration.PairingsCancelOnSteps a b (x' i) ∧ L2Filtration.PairingsCancelOnSteps a b (y' i)) (c : ι → Prop) [DecidablePred c]
    (t : Matrix κ ι K) (α : ι → ℝ) : rank (subInProof_85 t (fun i => if c i then x' i else y' i ⊞₂ b) α) =
      rank (subInProof_85 t (fun i => if c i then x i else y i ⊞₂ b) α) := by
  have o' : L2Filtration.IsOpposite a (mapFiltration ψ (hψ Unit) b) := ha ▸ FiniteMassSubmoduleSystem.coneInProof_5 ψ _ o
  have cardBound_4 := fun i => FiniteMassSubmoduleSystem.coneInProof_4 ψ (hψ Unit) o (k i).1
  have grpOverEqSpan := fun i => FiniteMassSubmoduleSystem.coneInProof_4 ψ (hψ Unit) o (k i).2
  simp only [ha, hx, hy] at cardBound_4 grpOverEqSpan
  rw [← hψ κ (subInProof_85 t (fun i => if c i then x i else y i ⊞₂ b) α), appMatrix_2 ψ (hψ Unit)]
  have e : (fun i => mapFiltration ψ (hψ Unit) (if c i then x i else y i ⊞₂ b)) =
      fun i => if c i then x' i else y' i ⊞₂ mapFiltration ψ (hψ Unit) b :=
    funext fun i => by split_ifs <;> simp [FiniteMassSubmoduleSystem.coneIdentity, hx, hy]
  rw [e, subSubmoduleSystemGt, subSubmoduleSystemGt]
  exact submoduleSystemSub_7 o o' x' y' (fun i => ⟨(k' i).1, cardBound_4 i⟩) (fun i => ⟨(k' i).2, grpOverEqSpan i⟩) _ _ α α

end tagInProof_12

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

theorem subalgebraInProof_33 {R : Type} [CommRing R] {g : stableGL R} {d d' : ℕ} (h : stableGL.ActsBelow g d) (hd : d ≤ d') :
    stableGL.ActsBelow g d' := by
  refine ⟨fun l hl => h.1 l (hd.trans hl), fun l hl => ?_⟩
  rcases lt_or_ge l d with hl' | hl'
  · exact (h.2 l hl').trans (Finset.range_subset_range.2 hd)
  · rw [h.1 l hl']
    exact Finsupp.support_single_subset.trans (by simpa using hl)

theorem toLinearMapBound {g : stableGL (ZMod p)} {d : ℕ} (h : stableGL.ActsBelow g d) :
    (coordSubspace p d).map g.1.toLinearMap ≤ coordSubspace p d := by
  conv_lhs => rw [coordSubspace, Finsupp.supported_eq_span_single]
  rw [Submodule.map_span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact supportIff_3.2 (h.2 i (by simpa using hi))

theorem toLinearMapIdentity_5 {g : stableGL (ZMod p)} {d : ℕ} (h : stableGL.ActsBelow g d) (h' : stableGL.ActsBelow g⁻¹ d) :
    (coordSubspace p d).map g.1.toLinearMap = coordSubspace p d := by
  exact le_antisymm (toLinearMapBound h) fun v hvImpl =>
    ⟨(g⁻¹).1 v, toLinearMapBound h' ⟨v, hvImpl, rfl⟩, g.1.apply_symm_apply v⟩

theorem spanIdentity_32 (d d' : FpSpace p) :
    span (ZMod p) {d + d'} ⊔ span (ZMod p) {d'} = span (ZMod p) {d} ⊔ span (ZMod p) {d'} := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [span_singleton_le_iff_mem]
  · exact add_mem (mem_sup_left (mem_span_singleton_self d))
      (mem_sup_right (mem_span_singleton_self d'))
  · simpa using sub_mem (mem_sup_left (mem_span_singleton_self (d + d')))
      (mem_sup_right (mem_span_singleton_self d'))

private theorem spanEqBot_2 {u v : FpSpace p} {φ : FpDual p} (hu : φ u ≠ 0) (hvImpl : φ v = 0) :
    span (ZMod p) {u} ⊓ span (ZMod p) {v} = ⊥ := by
  refine eq_bot_iff.2 fun w ⟨hw, hw'⟩ => ?_
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hw
  obtain ⟨c', hc⟩ := mem_span_singleton.1 hw'
  have e := congrArg φ hc
  rw [map_smul, map_smul, hvImpl, _root_.smul_zero, smul_eq_mul] at e
  simp [(mul_eq_zero.1 e.symm).resolve_right hu]

def Tag.intermediateFieldGt (d₀ : ℕ) : Tag p → Submodule (ZMod p) (FpSpace p)
  | .inl d => span (ZMod p) {d}
  | .inr φ => LinearMap.ker φ.1 ⊓ coordSubspace p d₀

def Tag.BelowInProof (d₀ : ℕ) : Tag p → Prop
  | .inl d => d ∈ coordSubspace p d₀
  | .inr φ => ∀ i, d₀ ≤ i → φ.1 (Finsupp.single i 1) = 0

theorem Tag.tagAtTop : ∀ τ : Tag p, ∀ᶠ d₀ in atTop, τ.BelowInProof d₀ := by
  rintro (d | ⟨φ, hφ⟩)
  · exact vMembership_8 d
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hφ.2
    filter_upwards [eventually_ge_atTop N] with d₀ hd i hi using hN i (hd.trans hi)

theorem Tag.BelowInProof.coordLeWithZero {d₀ : ℕ} : ∀ {τ : Tag p}, τ.BelowInProof d₀ → τ.intermediateFieldGt d₀ ≤ coordSubspace p d₀ := by
  rintro (d | φ) h
  · exact (span_singleton_le_iff_mem _ _).2 h
  · exact inf_le_right

theorem Tag.moveEqToLinearMap {d₀ : ℕ} {g : eventuallyFixingGL p} (hg : (coordSubspace p d₀).map g.1.toLinearMap = coordSubspace p d₀) :
    ∀ τ : Tag p, (τ.move g).intermediateFieldGt d₀ = (τ.intermediateFieldGt d₀).map g.1.toLinearMap := by
  rintro (d | φ)
  · simp [Tag.move, Tag.intermediateFieldGt, Submodule.map_span]
  · rw [Tag.move, Tag.intermediateFieldGt, Tag.intermediateFieldGt, Submodule.map_inf _ g.1.injective, hg,
      Submodule.map_equiv_eq_comap_symm, LinearMap.ker_comp]

variable {G : PrimePowerFiltrationRule W j} (T : DirectionalUltralimit (stableGLAction W j) (coordBoxSum G)) [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ}
  (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)

include h hG

theorem moveSubgroupZModEq {d₀ : ℕ} {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d₀) {g' : FpSpace p ≃ₗ[ZMod p] FpSpace p}
    (lift : ∀ a, g' (reduceModP a) = reduceModP (g.1 a)) {BsImpl finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)}
    (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) (e : finrankZModSubmodule = BsImpl.map g'.toLinearMap) :
    T.b.smul g (lowOnePoint T BsImpl) = lowOnePoint T finrankZModSubmodule ∧ T.b.smul g (existsIsUnitFactorial T d₀ BsImpl) = existsIsUnitFactorial T d₀ finrankZModSubmodule := by
  have hρ : ∀ d, d₀ ≤ d → (stableGLAction W j).smul g (subspaceFiltration G BsImpl d) = subspaceFiltration G finrankZModSubmodule d := fun d hd => by
    rw [subgroupZModEqMatrixZMod]
    exact matrixZModEqOnePoint h hG (hB.trans (finsuppSupportedMonoLe hd)) (subalgebraInProof_33 hg hd) fun a => by
      rw [← lift, e]; simp [mem_map_equiv]
  have ev := (eventually_ge_atTop d₀).mono hρ
  refine ⟨?_, by rw [existsIsUnitFactorial, existsIsUnitFactorial, DirectionalUltralimit.stepEq, hρ d₀ le_rfl]⟩
  rw [lowOnePoint, lowOnePoint, T.act_low g _ (rangeRenamingOnePoint h hG hB)]
  exact T.lowIdentity_2 ((rangeRenamingOnePoint h hG hB').congr (ev.mono fun _ e => e.symm)) ev

theorem belowEqIsLeft {d₀ : ℕ} : ∀ {τ : Tag p}, τ.BelowInProof d₀ →
    Sum.elim (fun d => lowOnePoint T (span (ZMod p) {d})) (fun φ => T.embed.mapFiltration (hyperplaneFiltration D η l G φ.1)) τ =
      if τ.isLeft then lowOnePoint T (τ.intermediateFieldGt d₀) else existsIsUnitFactorial T d₀ (τ.intermediateFieldGt d₀) ⊞₂ spanRangeSubgroupZMod T D η l d₀ := by
  rintro (d | φ) hb
  · rfl
  · exact linearMapIdentity_3 T h hG φ.2 hb

theorem matrixConditionGtFinsuppSingle :
    MatrixCondition_17 (Sum.elim (fun d => lowOnePoint T (span (ZMod p) {d})) fun φ => T.embed.mapFiltration (hyperplaneFiltration D η l G φ.1))
      (Tag.move (p := p)) := by
  intro g ι κ _ _ t a α
  obtain ⟨d₀, ha, ha', hi, hi'⟩ := ((eventually_all.2 fun i => Tag.tagAtTop (a i)).and
    ((eventually_all.2 fun i => Tag.tagAtTop (Tag.move g (a i))).and
    ((stableGL.atTopSubgroup (⟨g.1, g.2⟩ : stableGL (ZMod p))).and
      (stableGL.atTopSubgroup (⟨g.1, g.2⟩ : stableGL (ZMod p))⁻¹)))).exists
  have gam_3 := toLinearMapIdentity_5 hi hi'
  obtain ⟨b, -, hb, hl⟩ := subgroupIdentity (p := p) (n := j)
  obtain ⟨G', hG', hinImpl⟩ := hl _ d₀ hi
  have lift : ∀ a, g.1 (reduceModP a) = reduceModP (G'.1 a) := fun a => by rw [← hb, hG']
  have s := fun i => Tag.BelowInProof.coordLeWithZero (ha i)
  have s' := fun i => Tag.BelowInProof.coordLeWithZero (ha' i)
  have mv := fun i => moveSubgroupZModEq T h hG hinImpl lift (s i) (s' i) (Tag.moveEqToLinearMap gam_3 (a i))
  have left : ∀ τ : Tag p, (τ.move g).isLeft = τ.isLeft := by rintro (_ | _) <;> rfl
  have pe' := fun i => belowEqIsLeft T h hG (ha' i)
  simp only [left] at pe'
  simp only [fun i => belowEqIsLeft T h hG (ha i), pe']
  exact appCone_2 (T.b.hom G') (T.b.rank_hom_app G') (leRfl_11 T h hG d₀)
    (moveSubgroupZModEq T h hG hinImpl lift le_rfl le_rfl gam_3.symm).2 (fun i => (mv i).1) (fun i => (mv i).2)
    (fun i => ⟨eventuallyGeAtTopMono T h hG (s i), leRflEventuallyGeAtTop T h hG (s i)⟩)
    (fun i => ⟨eventuallyGeAtTopMono T h hG (s' i), leRflEventuallyGeAtTop T h hG (s' i)⟩)
    (fun i => (a i).isLeft = true) t α

theorem spanZMod {d : FpSpace p} {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hd : φ d ≠ 0) :
    L2Filtration.IsOpposite (lowOnePoint T (span (ZMod p) {d})) (T.embed.mapFiltration (hyperplaneFiltration D η l G φ)) := by
  obtain ⟨d₀, hd₀, hb⟩ := ((vMembership_8 d).and (Tag.tagAtTop (.inr ⟨φ, hφ⟩))).exists
  have hB := (span_singleton_le_iff_mem _ _).2 hd₀
  rw [linearMapIdentity_3 T h hG hφ hb]
  refine elimLam T h hG hB inf_le_right (eq_bot_iff.2 ?_)
    (linearMapIdentity_4 hB (mem_span_singleton_self d) hd)
  rintro v ⟨hvImpl, hv', -⟩
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hvImpl
  simp_all [LinearMap.mem_ker]

theorem spanGtFinsuppSingle :
    SubfieldMatrixConditionElimTagData (fun d => lowOnePoint T (span (ZMod p) {d})) fun φ => T.embed.mapFiltration (hyperplaneFiltration D η l G φ) := by
  have z : (0 : ℕ) < 2 := two_pos
  have w : (1 : ℕ) < 2 := one_lt_two
  have hb : ∀ k, k < 2 → ∀ i, 2 ≤ i → coordFunctional p k (Finsupp.single i 1) = 0 :=
    fun k hk i hi => (finsuppLapplyIdentity_2 k i).trans (if_neg (by omega))
  have H0 := linearMapIdentity_3 T h hG (eventuallyGtAtTopMono 0) (hb 0 z)
  have H1 := linearMapIdentity_3 T h hG (eventuallyGtAtTopMono 1) (hb 1 w)
  have hPowBound_118 := linearMapIdentity_3 T h hG addIdentityZMod (d₀ := 2) fun i hi => by
    simp [hb 0 z i hi, hb 1 w i hi]
  have m : ∀ i, i < 2 → span (ZMod p) {e p i} ≤ coordSubspace p 2 :=
    fun i hi => (span_singleton_le_iff_mem _ _).2 (finsuppSingleMemSupportedMem hi)
  have toAffinePoint_10 : ∀ i k, i ≠ k → k < 2 → e p k ∈ LinearMap.ker (coordFunctional p i) ⊓ coordSubspace p 2 :=
    fun i k hik hk => ⟨by simp [LinearMap.mem_ker, finsuppLapplyIdentity_2, hik], finsuppSingleMemSupportedMem hk⟩
  have submoduleMatrix_6 := linearMapIdentity_4 inf_le_right (toAffinePoint_10 0 1 zero_ne_one w) (φ := coordFunctional p 1) (by simp [finsuppLapplyIdentity_2])
  have finSuccEquivGtScalarColumnImage := spanEqBot_2 (φ := coordFunctional p 0) (u := e p 0) (v := e p 1) (by simp [finsuppLapplyIdentity_2])
    (by simp [finsuppLapplyIdentity_2])
  have rangeIdentity_3 := matrixEqZero_38 T h hG (m 0 z) (m 1 w) finSuccEquivGtScalarColumnImage
  refine ⟨?_, matrixConditionGtFinsuppSingle T h hG, fun c d hc => ?_, fun c φ hc hφ => ?_, valueEqZero_153 T h hG (m 0 z),
    spanZMod T h hG (eventuallyGtAtTopMono 0) (by simp [finsuppLapplyIdentity_2]), rangeIdentity_3, ?_, ?_, ?_, ?_⟩
  · rw [span_singleton_eq_bot.2 rfl, botEqZero_3 T h hG]
  · rw [span_singleton_smul_eq (isUnit_iff_ne_zero.2 hc)]
  · obtain ⟨d₀, hd⟩ := (Tag.tagAtTop (.inr ⟨φ, hφ⟩ : Tag p)).exists
    have hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0 := hd
    rw [linearMapIdentity_3 T h hG ((iffNeEqSmulEqZero hc).2 hφ) (fun i hi => by simp [hd i hi]), linearMapIdentity_3 T h hG hφ hd,
      LinearMap.ker_smul _ _ hc]
  · have o := spanZMod T h hG (eventuallyGtAtTopMono 1) (d := e p 1) (by simp [finsuppLapplyIdentity_2])
    have n0 : 0 ≤ conePairing (lowOnePoint T (span (ZMod p) {e p 0})) (T.embed.mapFiltration (hyperplaneFiltration D η l G (coordFunctional p 1))) := by
      rw [H1]
      exact matrixNonneg_7 T h hG
        ((span_singleton_le_iff_mem _ _).2 (toAffinePoint_10 1 0 one_ne_zero z)) inf_le_right
    linarith [L2Filtration.IsOpposite.matrixNonpos o (lowOnePoint T (span (ZMod p) {e p 0}))]
  · rw [H0, H1]
    exact matrixIdentity_156 T h hG inf_le_right inf_le_right submoduleMatrix_6
  · have hMaxEqLeAntisymm : span (ZMod p) {e p 0 + e p 1} ≤ coordSubspace p 2 :=
      (span_singleton_le_iff_mem _ _).2 (add_mem (finsuppSingleMemSupportedMem z) (finsuppSingleMemSupportedMem w))
    rw [hBSupLeEq T h hG hMaxEqLeAntisymm (m 1 w) (spanEqBot_2 (φ := coordFunctional p 0) (by simp [finsuppLapplyIdentity_2]) (by simp [finsuppLapplyIdentity_2])),
      hBSupLeEq T h hG (m 0 z) (m 1 w) finSuccEquivGtScalarColumnImage, spanIdentity_32]
  · have subringInProof_89 := (sup_comm _ _).trans (linearMapIdentity_4 inf_le_right (toAffinePoint_10 1 0 one_ne_zero z)
      (φ := coordFunctional p 0 + coordFunctional p 1) (by simp [finsuppLapplyIdentity_2]))
    have hLinearMapKer : LinearMap.ker (coordFunctional p 0 + coordFunctional p 1) ⊓ coordSubspace p 2 ⊓ (LinearMap.ker (coordFunctional p 1) ⊓ coordSubspace p 2)
        = LinearMap.ker (coordFunctional p 0) ⊓ coordSubspace p 2 ⊓ (LinearMap.ker (coordFunctional p 1) ⊓ coordSubspace p 2) := by
      ext v
      simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> simp_all
    rw [hPowBound_118, H1, H0, onePointIdentity_11 T h hG inf_le_right inf_le_right,
      onePointIdentity_11 T h hG inf_le_right inf_le_right, subringInProof_89, submoduleMatrix_6, hLinearMapKer]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
