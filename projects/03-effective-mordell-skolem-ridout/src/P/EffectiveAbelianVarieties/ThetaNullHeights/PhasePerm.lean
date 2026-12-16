import P.EffectiveAbelianVarieties.ThetaNullHeights.LiftConditionLiftCondition
import P.EffectiveAbelianVarieties.HermiteReduction.BaseEqFibre
import P.EffectiveAbelianVarieties.ThetaNullHeights.ExistsNullCondition

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open ThetaCharacteristics.K Matrix Complex ExplicitAbelianVarieties QExpansionSystems Arithmetic.V.EffectiveForm

namespace LiftCondition_219

variable {g M : ℕ} {δ : Type}

structure PermEquivPermPhaseData (g M : ℕ) (δ : Type) where
  sub : PhaseSurjectiveSurjectivePhaseData g M
  perm : Equiv.Perm δ
  phase : δ → ℂ
  powEqOne : ∀ j, phase j ^ (4 * M ^ 2) = 1

def PermEquivPermPhaseData.NullCondition (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (k : ℕ) (t : PermEquivPermPhaseData g M δ)
    (Ω W : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ expInProof M Ω = c • t.sub.null W ∧
    ∀ j, Φ Ω j ^ 4 = c ^ (4 * k) * (t.phase j * Φ W (t.perm j)) ^ 4

def PermEquivPermPhaseData.NullConditionCondition (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (k : ℕ) (t : PermEquivPermPhaseData g M δ) : Prop :=
  (∀ Ω, subringMvPolynomial Ω → ∃ W, subringMvPolynomial W ∧ t.NullCondition Φ k Ω W) ∧ ∀ W, subringMvPolynomial W → ∃ Ω, subringMvPolynomial Ω ∧ t.NullCondition Φ k Ω W

def PermEquivPermPhaseData.valueImpl (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (n : ℕ) (t : PermEquivPermPhaseData g M δ)
    (W : Matrix (Fin g) (Fin g) ℂ) (j : δ) : ℂ :=
  (t.phase j * ((n : ℂ) * Φ W (t.perm j))) ^ 4

def PermEquivPermPhaseData.reflImpl : PermEquivPermPhaseData g M δ :=
  ⟨⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩, Equiv.refl δ, fun _ => 1,
    fun _ => one_pow _⟩

def PermEquivPermPhaseData.trans (r s : PermEquivPermPhaseData g M δ) : PermEquivPermPhaseData g M δ :=
  ⟨⟨s.sub.map ∘ r.sub.map, fun b => r.sub.phase b * s.sub.phase (r.sub.map b), s.sub.surjective.comp r.sub.surjective,
    fun b => by rw [mul_pow, r.sub.powEqOne, s.sub.powEqOne, one_mul], fun χ h => s.sub.relBound_6 _ (r.sub.relBound_6 χ h)⟩,
    r.perm.trans s.perm, fun j => r.phase j * s.phase (r.perm j),
    fun j => by rw [mul_pow, r.powEqOne, s.powEqOne, one_mul]⟩

variable {Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ} {k : ℕ}

theorem PermEquivPermPhaseData.reflIdentity_3 (W : Matrix (Fin g) (Fin g) ℂ) :
    (PermEquivPermPhaseData.reflImpl : PermEquivPermPhaseData g M δ).sub.null W = expInProof M W :=
  funext fun _ => one_mul _

theorem PermEquivPermPhaseData.reflNullCondition (Ω : Matrix (Fin g) (Fin g) ℂ) : (PermEquivPermPhaseData.reflImpl : PermEquivPermPhaseData g M δ).NullCondition Φ k Ω Ω :=
  ⟨1, one_ne_zero, by rw [PermEquivPermPhaseData.reflIdentity_3, one_smul], fun j => by simp [PermEquivPermPhaseData.reflImpl]⟩

theorem PermEquivPermPhaseData.reflInProof_6 : (PermEquivPermPhaseData.reflImpl : PermEquivPermPhaseData g M δ).NullConditionCondition Φ k :=
  ⟨fun Ω mvPowerSeriesPderiv => ⟨Ω, mvPowerSeriesPderiv, PermEquivPermPhaseData.reflNullCondition Ω⟩, fun Ω mvPowerSeriesPderiv => ⟨Ω, mvPowerSeriesPderiv, PermEquivPermPhaseData.reflNullCondition Ω⟩⟩

theorem PermEquivPermPhaseData.NullCondition.trans {r s : PermEquivPermPhaseData g M δ} {Ω W Z : Matrix (Fin g) (Fin g) ℂ}
    (hr : r.NullCondition Φ k Ω W) (hs : s.NullCondition Φ k W Z) : (r.trans s).NullCondition Φ k Ω Z := by
  obtain ⟨c, c0, h₁, h₂⟩ := hr
  obtain ⟨d, d0, k₁, k₂⟩ := hs
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, fun j => ?_⟩
  · simp only [h₁, Pi.smul_apply, PhaseSurjectiveSurjectivePhaseData.null, k₁, smul_eq_mul, Function.comp_apply, PermEquivPermPhaseData.trans]
    ring
  · rw [h₂ j, mul_pow _ (Φ W _), k₂]
    simp only [PermEquivPermPhaseData.trans, Equiv.trans_apply]
    ring

theorem nullConditionIdentity (hΦ : EquivPermCondition_9 M Φ k) (T : SymMapSymSymMapData (Fin g)) :
    ∃ t : PermEquivPermPhaseData g M δ, ∀ Ω W κ, subringMvPolynomial Ω → subringMvPolynomial W → T.MatrixDetCondition_2 Ω W κ → t.NullCondition Φ k Ω W := by
  obtain ⟨s, π, ζ, hζ, h⟩ := hΦ T
  exact ⟨⟨s, π, ζ, hζ⟩, fun Ω W κ mvPowerSeriesPderiv hW hT => ⟨κ, hT.1, (h Ω W κ mvPowerSeriesPderiv hW hT).1, (h Ω W κ mvPowerSeriesPderiv hW hT).2⟩⟩

theorem existsNullCondition_10 (hΦ : EquivPermCondition_9 M Φ k) {Ω W : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω)
    (c : Relation.ReflTransGen ExplicitAbelianVarieties.MatrixTranslateIsSymmPhaseCases Ω W) : ∃ t : PermEquivPermPhaseData g M δ, t.NullConditionCondition Φ k ∧ t.NullCondition Φ k Ω W := by
  induction c with
  | refl => exact ⟨PermEquivPermPhaseData.reflImpl, PermEquivPermPhaseData.reflInProof_6, PermEquivPermPhaseData.reflNullCondition _⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := ExplicitAbelianVarieties.MatrixTranslateIsSymmPhaseCases.existsMatrix_7 st
    obtain ⟨s, hs⟩ := nullConditionIdentity hΦ T
    have key (Z) (hZImpl : subringMvPolynomial Z) : s.NullCondition Φ k Z (f Z) :=
      (hf Z hZImpl).2.2.elim fun κ hκ => hs _ _ κ hZImpl (hf Z hZImpl).1 hκ
    refine ⟨r.trans s, ⟨fun X hX => ?_, fun Z hZImpl => ?_⟩, r₂.trans (key _ (reflTail_2 c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, e.trans (key Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z hZImpl).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, e.trans (key Y hY)⟩

theorem cNeNull {t t' : PermEquivPermPhaseData g M δ} {Ω W Z : Matrix (Fin g) (Fin g) ℂ} (ht : t.NullCondition Φ k Ω W)
    (ht' : t'.NullCondition Φ k Ω Z) (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ t.sub.null W = c • t'.sub.null Z ∧
      t.valueImpl Φ n W = c ^ (4 * k) • t'.valueImpl Φ n Z := by
  obtain ⟨c, hc, h₁, h₂⟩ := ht
  obtain ⟨d, hd, k₁, k₂⟩ := ht'
  refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_, funext fun j => ?_⟩
  · rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]
  · have e := (h₂ j).symm.trans (k₂ j)
    have c0 : c ^ (4 * k) ≠ 0 := pow_ne_zero _ hc
    simp only [PermEquivPermPhaseData.valueImpl, Pi.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ c0
    calc c ^ (4 * k) * (t.phase j * ((n : ℂ) * Φ W (t.perm j))) ^ 4
        = (n : ℂ) ^ 4 * (c ^ (4 * k) * (t.phase j * Φ W (t.perm j)) ^ 4) := by ring
      _ = (n : ℂ) ^ 4 * (d ^ (4 * k) * (t'.phase j * Φ Z (t'.perm j)) ^ 4) := by rw [e]
      _ = c ^ (4 * k) * ((c⁻¹ * d) ^ (4 * k) * (t'.phase j * ((n : ℂ) * Φ Z (t'.perm j))) ^ 4) := by
        rw [mul_pow c⁻¹, inv_pow]
        field_simp

private theorem phaseEqOne_2 (hM : M ≠ 0) (s : PhaseSurjectiveSurjectivePhaseData g M) (b c : toLexInProof (Fin g) M) :
    ‖s.phase b‖ = 1 ∧ ‖phaseInProof_2 c‖ = 1 :=
  ⟨norm_eq_one_of_pow_eq_one (s.powEqOne b) (by positivity), norm_eq_one_of_pow_eq_one (powEqOne_2 c) (by positivity)⟩

private theorem nullEqIntermediateField (hM : M ≠ 0) (s : PhaseSurjectiveSurjectivePhaseData g M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω)
    (b : toLexInProof (Fin g) M) : ‖s.null Ω b‖ = ‖intermediateFieldInProof Ω (mvPolynomialEqAeval (s.map b))‖ := by
  rw [PhaseSurjectiveSurjectivePhaseData.null, mulIdentity_20 h.1, norm_mul, norm_mul, (phaseEqOne_2 hM s b b).1,
    (phaseEqOne_2 hM s b _).2, one_mul, one_mul]

private theorem isOfFinOrderInProof (hM : M ≠ 0) (b : toLexInProof (Fin g) M) : IsOfFinOrder (phaseInProof_2 b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, powEqOne_2 b⟩

private theorem isOfFinOrderPhase_2 (hM : M ≠ 0) (s : PhaseSurjectiveSurjectivePhaseData g M) (b : toLexInProof (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.powEqOne b⟩

private theorem cardLePow_3 (g : ℕ) : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
  rw [Sym2.card, Fintype.card_fin]
  exact Nat.choose_le_pow _ _

private theorem nullGt (hM : M ≠ 0) (s : PhaseSurjectiveSurjectivePhaseData g M) (b : toLexInProof (Fin g) M) :
    DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixInProof_94 M ξ)} (2 * g + 2) fun ξ => s.null (matrixInProof_94 M ξ) b :=
  (((keyElim g M (s.map b) none).mulGt_2 (isOfFinOrderInProof hM (s.map b))).mulGt_2
    (isOfFinOrderPhase_2 hM s b)).congr fun ξ hξ => by
      rw [PhaseSurjectiveSurjectivePhaseData.null, mulIdentity_20 hξ.1, intermediateFieldIdentity_3 hξ.1, Option.elim_none, one_mul]

private theorem nullLeFactorial (hM : M ≠ 0) (s : PhaseSurjectiveSurjectivePhaseData g M) {ξ : Sym2 (Fin g) → ℂ}
    (h : PhaseCondition_2 (1 / (4 * (g + 1).factorial : ℕ)) (matrixInProof_94 M ξ)) (b : toLexInProof (Fin g) M) :
    ‖s.null (matrixInProof_94 M ξ) b‖ ≤ (12 ^ (4 * (g + 1).factorial * g) : ℕ) := by
  have intermediateFieldFrame : 4 * (g + 1).factorial ≠ 0 := by positivity
  have k := h.mvPolynomialPolynomial_3 (by positivity)
  generalize matrixInProof_94 M ξ = Ω at h k ⊢
  rw [nullEqIntermediateField hM _ k, ← elimIdentityEq k.1]
  exact (normLePow_4 intermediateFieldFrame h _ _).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])

private theorem phaseEqOne (hM : M ≠ 0) (t : PermEquivPermPhaseData g M δ) (j : δ) : ‖t.phase j‖ = 1 :=
  norm_eq_one_of_pow_eq_one (t.powEqOne j) (by positivity)

private theorem valueEqPerm (hM : M ≠ 0) (t : PermEquivPermPhaseData g M δ) (n : ℕ) (W : Matrix (Fin g) (Fin g) ℂ) (j : δ) :
    ‖t.valueImpl Φ n W j‖ = ‖(n : ℂ) * Φ W (t.perm j)‖ ^ 4 := by
  rw [PermEquivPermPhaseData.valueImpl, norm_pow, norm_mul (t.phase j), phaseEqOne hM, one_mul]

private theorem mulGtIsRight [Fintype δ] {n A : ℕ} (hM : M ≠ 0) (hs : PosCardLeCardVectorData M Φ n A) (t : PermEquivPermPhaseData g M δ)
    (j : δ) : DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixInProof_94 M ξ)} (4 * (A + Fintype.card (Sym2 (Fin g)))) fun ξ =>
      t.valueImpl Φ n (matrixInProof_94 M ξ) j :=
  ((hs.domainGtNull (t.perm j)).mulGt_2
    (isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, t.powEqOne j⟩)).pow 4

private theorem cardBound_10 [Fintype δ] (hM : M ≠ 0) (p : PermEquivPermPhaseData g M δ → Prop) :
    Finite {t // p t} ∧ Nat.card {t // p t} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) *
      (Fintype.card δ ^ Fintype.card δ * (4 * M ^ 2) ^ Fintype.card δ) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {t // p t} → (toLexInProof (Fin g) M → toLexInProof (Fin g) M × Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) × (δ → δ) ×
      (δ → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) := fun t =>
    (fun b => (t.1.sub.map b, ⟨t.1.sub.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (t.1.sub.powEqOne b)⟩),
      t.1.perm, fun j => ⟨t.1.phase j, (Polynomial.mem_nthRootsFinset h 1).2 (t.1.powEqOne j)⟩)
  have inj : Function.Injective f := by
    rintro ⟨⟨s, π, ζ, hζ⟩, _⟩ ⟨⟨s', π', ζ', hζ'⟩, _⟩ e
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    have hs : s = s' := PhaseSurjectiveSurjectivePhaseData.ext (funext fun b => congrArg Prod.fst (congrFun e₁ b))
      (funext fun b => congrArg (·.2.1) (congrFun e₁ b))
    have hπ : π = π' := Equiv.ext (congrFun e₂)
    have hz : ζ = ζ' := funext fun j => congrArg Subtype.val (congrFun e₃ j)
    subst hs hπ hz
    rfl
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (toLexInProof (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have r : Nat.card (Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) ≤ 4 * M ^ 2 := by
    rw [Nat.card_eq_finsetCard]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  simp only [Nat.card_prod, Nat.card_fun, e, Nat.card_eq_fintype_card (α := δ)]
  gcongr

def cardInProof (g M A : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) * ((A + 1) ^ A * (4 * M ^ 2) ^ A) +
  M ^ (2 * g) + (g + 1) ^ 2 + 4 * (A + (g + 1) ^ 2) + (2 * g + 2) + M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) +
  12 ^ (4 * (g + 1).factorial * g) + A ^ 4 + A

theorem cardLeAdd_25 {G G' : ℕ → ℕ} (hG : Lift G G') (g M A : ℕ) : cardInProof g M A ≤ G' (g + M + A) := by
  have h := hG.1
  have lv : ∀ {x : ℕ}, x ≤ g + M + A → x ≤ G^[2] (g + M + A) := fun hx => hx.trans (h.bLePow _ _)
  have n2Impl : ∀ {x : ℕ}, x ≤ 1000 → x ≤ G^[2] (g + M + A) := fun hx => hx.trans (h.powBoundInProof_7 _)
  have g2 := lv (x := g) (by omega)
  have M2 := lv (x := M) (by omega)
  have A2 := lv (x := A) (by omega)
  have valuationLtPow := n2Impl (x := 1) (by norm_num)
  have hPhase_3 := n2Impl (x := 2) (by norm_num)
  have hPhase_2 := n2Impl (x := 4) (by norm_num)
  have hPhase := n2Impl (x := 12) (by norm_num)
  have tg : 2 * g ≤ G^[3] (g + M + A) := h.mulLeMax hPhase_3 g2
  have g1 : g + 1 ≤ G^[3] (g + M + A) := h.add_memInProof g2 valuationLtPow
  have ModelElimCondition : M ^ 2 ≤ G^[3] (g + M + A) := h.derivIdealSheafIterate_pow_le M2 hPhase_3
  have A1 : A + 1 ≤ G^[3] (g + M + A) := h.add_memInProof A2 valuationLtPow
  have BallSigCondition : A ^ 4 ≤ G^[3] (g + M + A) := h.derivIdealSheafIterate_pow_le A2 hPhase_2
  have AbsNatAbsMaxNoIndexClass : M ^ (2 * g) ≤ G^[4] (g + M + A) := h.derivIdealSheafIterate_pow_le (h.up M2 (by norm_num)) tg
  have ptsImage : 4 * M ^ 2 ≤ G^[4] (g + M + A) := h.mulLeMax (h.up hPhase_2 (by norm_num)) ModelElimCondition
  have valuationLtIsAlgebraic : (g + 1) ^ 2 ≤ G^[4] (g + M + A) := h.derivIdealSheafIterate_pow_le g1 (h.up hPhase_3 (by norm_num))
  have hPowEqAddMem_4 : 2 * g + 2 ≤ G^[4] (g + M + A) := h.add_memInProof tg (h.up hPhase_3 (by norm_num))
  have subInProof_11 : (g + 1).factorial ≤ G^[4] (g + M + A) := h.factorialLeExp g1
  have submoduleSubfield : (A + 1) ^ A ≤ G^[4] (g + M + A) := h.derivIdealSheafIterate_pow_le A1 (h.up A2 (by norm_num))
  have MA : (4 * M ^ 2) ^ A ≤ G^[5] (g + M + A) := h.derivIdealSheafIterate_pow_le ptsImage (h.up A2 (by norm_num))
  have subalgebraInProof_6 : M ^ (2 * g) * (4 * M ^ 2) ≤ G^[5] (g + M + A) := h.mulLeMax AbsNatAbsMaxNoIndexClass ptsImage
  have MvPolynomialSubmoduleCondition : (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) ≤ G^[6] (g + M + A) := h.derivIdealSheafIterate_pow_le subalgebraInProof_6 (h.up AbsNatAbsMaxNoIndexClass (by norm_num))
  have ElimPolynomialCondition : (A + 1) ^ A * (4 * M ^ 2) ^ A ≤ G^[6] (g + M + A) := h.mulLeMax (h.up submoduleSubfield (by norm_num)) MA
  have T1 := h.mulLeMax MvPolynomialSubmoduleCondition ElimPolynomialCondition
  have ValuationAlgebraMapCondition : A + (g + 1) ^ 2 ≤ G^[5] (g + M + A) := h.add_memInProof (h.up A2 (by norm_num)) valuationLtIsAlgebraic
  have ArithmeticActionSpanBoundCondition : 4 * (A + (g + 1) ^ 2) ≤ G^[6] (g + M + A) := h.mulLeMax (h.up hPhase_2 (by norm_num)) ValuationAlgebraMapCondition
  have FlipCondition : M ^ 2 * (2 * g + 2) ≤ G^[5] (g + M + A) := h.mulLeMax (h.up ModelElimCondition (by norm_num)) hPowEqAddMem_4
  have rangeIdentity_3 : 4 * (g + 1).factorial ≤ G^[5] (g + M + A) := h.mulLeMax (h.up hPhase_2 (by norm_num)) subInProof_11
  have PrimesSubCondition : M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) ≤ G^[6] (g + M + A) := h.mulLeMax FlipCondition rangeIdentity_3
  have fg : 4 * (g + 1).factorial * g ≤ G^[6] (g + M + A) := h.mulLeMax rangeIdentity_3 (h.up g2 (by norm_num))
  have LatticeSubmoduleCondition_2 : 12 ^ (4 * (g + 1).factorial * g) ≤ G^[7] (g + M + A) := h.derivIdealSheafIterate_pow_le (h.up hPhase (by norm_num)) fg
  have s2 := h.add_memInProof T1 (h.up AbsNatAbsMaxNoIndexClass (by norm_num))
  have s3Impl := h.add_memInProof s2 (h.up valuationLtIsAlgebraic (by norm_num))
  have s4Impl := h.add_memInProof s3Impl (h.up ArithmeticActionSpanBoundCondition (by norm_num))
  have cardGt := h.add_memInProof s4Impl (h.up hPowEqAddMem_4 (by norm_num))
  have synthInstanceCheckSynthOrder := h.add_memInProof cardGt (h.up PrimesSubCondition (by norm_num))
  have valuationSubringMembership := h.add_memInProof synthInstanceCheckSynthOrder (h.up LatticeSubmoduleCondition_2 (by norm_num))
  have hLamIdentity_5 := h.add_memInProof valuationSubringMembership (h.up BallSigCondition (by norm_num))
  have hMulLeMulOfNonnegRightIdentity := h.add_memInProof hLamIdentity_5 (h.up A2 (by norm_num))
  exact hG.le hMulLeMulOfNonnegRightIdentity (by norm_num)

end LiftCondition_219

open LiftCondition_219 in
theorem liftCondition_153 : LiftCondition_219 := by
  intro G G' hG g M k n A δ _ Φ hL _ _ hΦ hs
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold factorialInProof; positivity) hL).ne'
  have hD := cardLeAdd_25 hG g M A
  generalize G' (g + M + A) = D at hD ⊢
  unfold cardInProof at hD
  generalize hT : 12 ^ (4 * (g + 1).factorial * g) = T at hD
  obtain ⟨fin, card⟩ := cardBound_10 (g := g) (M := M) (δ := δ) hM (PermEquivPermPhaseData.NullConditionCondition Φ k)
  let := Fintype.ofFinite {t : PermEquivPermPhaseData g M δ // t.NullConditionCondition Φ k}
  have intermediateFieldFrame : 4 * (g + 1).factorial ≠ 0 := by positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, MatrixIsSymmHermiteHermiteData Ω → PhaseCondition_2 (2 / (4 * (g + 1).factorial : ℕ)) Ω :=
    (factorialMatrix g).phaseInProof_3
  have one : (1 : ℝ) ≤ D := Nat.one_le_cast.2 (by have := Nat.one_le_pow 2 (g + 1) (Nat.succ_pos g); omega)
  have hFactorialEqCastLe : ((12 ^ (4 * (g + 1).factorial * g) : ℕ) : ℝ) ≤ D := Nat.cast_le.2 (by rw [hT]; omega)
  have powBoundInProof_717 : (A : ℝ) ^ 4 ≤ D := by exact_mod_cast (show A ^ 4 ≤ D by omega)
  have unit : ∀ B, DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixInProof_94 M ξ)} B fun ξ => expInProof_13 (0 : Sym2 (Fin g) →₀ ℕ) ξ * 1 :=
    fun B => ((DegreeMvPowerSeriesCondition.const IsOfFinOrder.one).congr fun ξ _ => by simp [expInProof_13]).mono B.zero_le
  have zMod_76 : ∀ (t : PermEquivPermPhaseData g M δ) {ξ : Sym2 (Fin g) → ℂ},
      PhaseCondition_2 (1 / (4 * (g + 1).factorial : ℕ)) (matrixInProof_94 M ξ) → ∀ j, ‖t.valueImpl Φ n (matrixInProof_94 M ξ) j‖ ≤ D :=
    fun t ξ h j => (valueEqPerm hM t n _ j).trans_le ((pow_le_pow_left₀ (norm_nonneg _)
      (hs.norm_le _ (h.mvPolynomialPolynomial_3 (by positivity)) h _) 4).trans powBoundInProof_717)
  let X : DomainReducedBaseDomainData (Sym2 (Fin g)) (CharZeroDerivationRankGermData g M) Unit δ {t : PermEquivPermPhaseData g M δ // t.NullConditionCondition Φ k}
      (4 * k) 0 :=
    { domain := {ξ | subringMvPolynomial (matrixInProof_94 M ξ)}
      reduced := {ξ | MatrixIsSymmHermiteHermiteData (matrixInProof_94 M ξ)}
      base := fun t ξ => t.1.sub.null (matrixInProof_94 M ξ)
      fibre := fun _ _ => 1
      form := fun t ξ => t.1.valueImpl Φ n (matrixInProof_94 M ξ)
      denominator := 0
      size := fun ξ => hermiteInProof (matrixInProof_94 M ξ)
      isOpen := isOpenMatrix
      isPreconnected := isPreconnectedMatrix
      hReducedSubsetDomain := fun ξ hξ => MatrixIsSymmHermiteHermiteData.pNeEval hξ
      lamMemIcc := fun ξ hξ t ht => matrixGtAdd hξ ht
      hDomainGtBase := fun t b => ⟨_, nullGt hM t.1.sub b⟩
      hDomainGtExp := fun _ _ => ⟨0, unit 0⟩
      cardGt_4 := fun t j => ⟨_, (mulGtIsRight hM hs t.1 j).congr fun _ _ => (one_mul _).symm⟩
      conjugate := fun t t' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := t.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := t'.2.1 Ω h₁
        obtain ⟨finiteIndexInProof, rfl⟩ := matrixIdentity_89 hM k₁.1
        obtain ⟨c, hc, e₁, e₂⟩ := cNeNull h₃ k₃ n
        exact ⟨finiteIndexInProof, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      reduce := fun t ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := t.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := sNeFractionalIdeal h₁
        obtain ⟨u, k₃, k₄⟩ := existsNullCondition_10 hΦ h₁ k₂
        obtain ⟨finiteIndexInProof, rfl⟩ := matrixIdentity_89 hM k₁.symm
        obtain ⟨c, hc, e₁, e₂⟩ := cNeNull h₃ k₄ n
        exact ⟨⟨u, k₃⟩, finiteIndexInProof, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      upper := ⟨M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial), D,
        {ξ | PhaseCondition_2 (1 / (4 * (g + 1).factorial : ℕ)) (matrixInProof_94 M ξ)},
        fun ξ hξ x => le_trans (mul_le_mul_of_nonneg_right (by gcongr; norm_num)
          (Finset.sum_nonneg fun i _ => mul_self_nonneg _)) (im _ hξ x),
        fun ξ hξ => PhaseCondition_2.mvPolynomialPolynomial_3 (by positivity) hξ, fun ξ hξ B hB t ht => (im _ hξ).shift intermediateFieldFrame hB ht,
        fun t ξ hξ => ⟨fun a => (nullLeFactorial hM t.1.sub hξ a).trans hFactorialEqCastLe, fun _ => norm_one.trans_le one,
          zMod_76 t.1 hξ⟩⟩
      lower := fun t ξ hξ => by
        obtain ⟨b, hb⟩ := MatrixIsSymmHermiteHermiteData.normBoundInProof_2 hξ hL
        obtain ⟨a, rfl⟩ := t.1.sub.surjective b
        exact ⟨⟨a, hb.trans_eq (nullEqIntermediateField hM _ (MatrixIsSymmHermiteHermiteData.pNeEval hξ) a).symm⟩, (), by norm_num⟩
      compact := fun r => ⟨_, matrixMembership_5 hM (isCompactBound g r), fun ξ hξ => hξ.1.pNeEval,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      reducedInProof := fun t ξ hξ u _ v hd _ => by
        refine valueEqZero_80 hM (MatrixIsSymmHermiteHermiteData.vEqZero_2 hξ hL (matrixIsSymm_2 v) (c := u)
          fun b => ?_)
        obtain ⟨a, rfl⟩ := t.1.sub.surjective b
        have p := phaseEqOne_2 hM t.1.sub a (t.1.sub.map a)
        have p0 : t.1.sub.phase a * phaseInProof_2 (t.1.sub.map a) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_mul, p.1, p.2]
          norm_num
        have k := (hd a).const_mul (t.1.sub.phase a * phaseInProof_2 (t.1.sub.map a))⁻¹
        simp only [PhaseSurjectiveSurjectivePhaseData.null, mulIdentity_20 (matrixIsSymm_2 _), ← mul_assoc (t.1.sub.phase a),
          mul_left_comm u, inv_mul_cancel_left₀ p0] at k
        simpa only [matrixIdentity_105] using k }
  have c₂ : Fintype.card (toLexInProof (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have cS : Nat.card {t : PermEquivPermPhaseData g M δ // t.NullConditionCondition Φ k} ≤
      (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) * ((A + 1) ^ A * (4 * M ^ 2) ^ A) := by
    refine card.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_))
    · exact (Nat.pow_le_pow_left (by have := hs.card_le; omega) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) hs.card_le)
    · exact Nat.pow_le_pow_right (by positivity) hs.card_le
  have sized : X.SizedImpl D :=
    { card := ⟨(cardLePow_3 g).trans (by omega), by
        rw [show Fintype.card (CharZeroDerivationRankGermData g M) = _ from c₂]; omega, by simp; omega,
        by have := hs.card_le; omega, by rw [← Nat.card_eq_fintype_card]; omega⟩
      degree := by simp [X]
      base := fun t a => (nullGt hM t.1.sub a).mono (by omega)
      fibre := fun _ _ => unit _
      form := fun t j => ((mulGtIsRight hM hs t.1 j).mono (by have := cardLePow_3 g; omega)).congr
        fun _ _ => (one_mul _).symm
      upper := fun ξ hξ B hB t ht => by
        have k := (im _ hξ).shift intermediateFieldFrame (le_trans (by omega) hB) ht
        exact ⟨PhaseCondition_2.mvPolynomialPolynomial_3 (by positivity) k, fun s => ⟨fun a => (nullLeFactorial hM s.1.sub k a).trans hFactorialEqCastLe,
          fun _ => norm_one.trans_le one, zMod_76 s.1 k⟩⟩ }
  refine ⟨_, _, X, sized, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    fun r hr => ?_, fun _ _ => rfl, rfl, ⟨PermEquivPermPhaseData.reflImpl, PermEquivPermPhaseData.reflInProof_6⟩, fun Ω mvPowerSeriesPderiv => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.sub.relBound_6 χ hχ (nNeValuation 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (nullEqIntermediateField hM _ (MatrixIsSymmHermiteHermiteData.pNeEval hξ) _).trans_le (MatrixIsSymmHermiteHermiteData.intermediateFieldLeFactorial hξ ha)⟩
  · obtain ⟨c, c0, hc⟩ := hr
    refine ⟨c ^ 4, by positivity, fun t ξ hξ => ?_⟩
    obtain ⟨j, hj⟩ := hc _ hξ
    refine ⟨t.1.perm.symm j, ?_⟩
    change _ * Real.exp (-(_ * hermiteInProof (matrixInProof_94 M ξ))) ≤ ‖t.1.valueImpl Φ n (matrixInProof_94 M ξ) (t.1.perm.symm j)‖
    rw [valueEqPerm hM, Equiv.apply_symm_apply, norm_mul, Complex.norm_natCast]
    have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hs.pos
    calc c ^ 4 * Real.exp (-(4 * r * hermiteInProof (matrixInProof_94 M ξ)))
        = (c * Real.exp (-(r * hermiteInProof (matrixInProof_94 M ξ)))) ^ 4 := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
      _ ≤ ‖Φ (matrixInProof_94 M ξ) j‖ ^ 4 := pow_le_pow_left₀ (by positivity) hj 4
      _ ≤ (n * ‖Φ (matrixInProof_94 M ξ) j‖) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) n1) 4
  · obtain ⟨ξ, rfl⟩ := matrixIdentity_89 hM mvPowerSeriesPderiv.1
    exact ⟨ξ, mvPowerSeriesPderiv, PermEquivPermPhaseData.reflIdentity_3 _, funext fun j => by simp [X, PermEquivPermPhaseData.valueImpl, PermEquivPermPhaseData.reflImpl]⟩

end Arithmetic.AbelianHeights.ThetaNullHeight
