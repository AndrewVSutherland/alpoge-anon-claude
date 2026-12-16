module

public import P.GaloisReductionEstimates.LiftingModels.Isomorphic

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Le
export _root_.ArithmeticProofFramework.ResidueGeometry.Le (valuationLeSize)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Le
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal
export _root_.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal (locInProof)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (bijectiveGtZMod spanIdentity submoduleInProof_68)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}

theorem IsUniformLocal.zModGt_9 {n : ℕ} {L L' : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables L L')) :
    IsUniformLocal fun ω (a : Fin 2 × Fin n) => (digitAt p a.2 ∘ ![L, L'] a.1) ω :=
  h.finTwoArrowEquivFinCasesGt.comp (uniqueApplySymmApply ((Equiv.arrowCongr (Equiv.refl _)
    (Equiv.ofBijective _ (bijectiveGtZMod n))).trans (Equiv.curry (Fin 2) (Fin n) (ZMod p)).symm))
theorem ConjMetricSpaceTheory.addIdentity_107 {R : Type} [CommRing R] (a : Fin 2 → R) (E₁ E₂ : MixedSampleSpace → R) :
    natDegreeNeEval a ![E₁, E₂] = fun ω => a 0 * E₁ ω + a 1 * E₂ ω := by
  funext ω
  simp [natDegreeNeEval, Fin.sum_univ_two]
namespace LiftingModel
open IsDenseAtTopTheory ConjMetricSpaceTheory
variable [W.IsDense] {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
  {ϱ realInProof_38 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : PrimePowerFiltrationRule W (j + 1)}
include h hG
private theorem Lift.finsuppEqAdd (hq : O.Lift ϱ γ q) (hq' : O.Lift realInProof_38 γ' q') (g : stableGLModPow p j) :
    AtTopMatrixCondition G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (realInProof_38 : ℝ))
      (q (evenForm (column g 0)) ⊞₂ q' (evenForm (column g 1))) ∧
    O.embed (q (evenForm (column g 0)) ⊞₂ q' (evenForm (column g 1))) =
      O.embed (ϱ • G.up (j + 1) (evenForm (column g 0)) ⊞₂ realInProof_38 • G.up (j + 1) (evenForm (column g 1))) ⊞₂
        (O.Z.F γ (reduceModP (column g 0)) ⊞₂ O.Z.F γ' (reduceModP (column g 1))) := by
  have m := hq.finsuppSingle_2 h hG g 0
  have m' := hq'.finsuppSingle_2 h hG g 1
  refine ⟨m.box h hG m', ?_⟩
  have d₀ := zModNeZero g 0
  have d₁ := zModNeZero g 1
  rw [O.huMatrixEq_2 h hG m.zModIff m'.zModIff, hq.submoduleZModEqZMod h hG d₀, hq'.submoduleZModEqZMod h hG d₁,
    O.finrankIdentityIdentity_7 h hG (O.subgroupZModEvalIff h hG g hq.isBoundedWeight d₀) (O.subgroupZModEvalIff h hG g hq'.isBoundedWeight d₁),
    O.huMatrixEq_2 h hG ((finsuppGeSubmoduleZMod h hG g 0).smul h hG ϱ).zModIff ((finsuppGeSubmoduleZMod h hG g 1).smul h hG realInProof_38).zModIff,
    O.huMatrixEq, O.huMatrixEq]
private theorem Lift.mvPolynomialDvdAeval (hq : O.Lift ϱ γ q) (hq' : O.Lift realInProof_38 γ' q') (hLamBound_3 : ϱ ≤ realInProof_38) (m : ℕ)
    (outPrime : O.Z.F γ (Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1) ⊞₂
        O.Z.F γ' (Finsupp.single 1 1) =
      O.Z.F γ (Finsupp.single 0 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1))
    {L L'} (hL : IsUniformLocal (pairVariables L L')) :
    q (fun ω => L ω + m • L' ω) ⊞₂ q' L' = q L ⊞₂ q' L' := by
  have u₀ := submoduleZModFinrankIdentity_4 (1 : stableGLModPow p j)
  obtain ⟨σ, rfl, rfl⟩ := u₀.residualByPowEqDecayLog hL
  obtain ⟨g, g₀, g₁⟩ := finrankIdentityIdentity_5 (a := (basisVec 0 + (m : ZMod (p ^ (j + 1))) • basisVec 1 : VectorModPow p j))
    (b := basisVec 1) (by rw [zModIdentity_4, zModIdentity_11, zModEqFinsupp, zModEqFinsupp]; exact linearIndependentZMod_6 _)
  have f₀ : evenForm (column g 0) = fun ω => evenForm (column 1 0) ω + m • evenForm (column 1 1) ω := by
    funext ω
    simp only [evenForm, g₀, formEqSym, mulEqMvPolynomial, finrankLeTotalDegree, nsmul_eq_mul]
  have f₁ : evenForm (column g 1) = evenForm (column 1 1) := by rw [g₁, finrankLeTotalDegree]
  change q (moveVar σ fun ω => evenForm (column 1 0) ω + m • evenForm (column 1 1) ω) ⊞₂ q' (moveVar σ (evenForm (column 1 1))) =
    q (moveVar σ (evenForm (column 1 0))) ⊞₂ q' (moveVar σ (evenForm (column 1 1)))
  rw [← hq.isCenteredEquivariant.eqv σ _ (u₀.addGt (m • ·)).computableGt, ← hq'.isCenteredEquivariant.eqv σ _ u₀.snd,
    ← hq.isCenteredEquivariant.eqv σ _ u₀.computableGt, ← isometrySmulLipschitzWithEq, ← isometrySmulLipschitzWithEq]
  congr 1
  have P := hq.finsuppEqAdd h hG hq' g
  have P₁ := hq.finsuppEqAdd h hG hq' 1
  rw [f₀, f₁] at P
  have sh : ∀ x : PrimePowerFiltrationRule W (j + 1), Eqv x → Le x x →
      ϱ • x (fun ω => evenForm (column 1 0) ω + m • evenForm (column 1 1) ω) ⊞₂ realInProof_38 • x (evenForm (column 1 1)) =
        ϱ • x (evenForm (column 1 0)) ⊞₂ realInProof_38 • x (evenForm (column 1 1)) := fun x e l =>
    Le.valuationLeSize (e.smul ϱ) (e.smul realInProof_38) (l.smulLeS hLamBound_3) m u₀
  have theta : AddSubmonoidIsFormCondition W evenEmbedding g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (realInProof_38 : ℝ)) =
      AddSubmonoidIsFormCondition W evenEmbedding (1 : stableGLModPow p j) (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (realInProof_38 : ℝ)) := by
    rw [finsuppEqSubmoduleZMod, finsuppEqSubmoduleZMod, f₀, f₁]
    exact sh _ eqvSubmodule submoduleInProof_68
  refine O.uIdentity_3 h hG (P.1.congr h hG theta).zModIff P₁.1.zModIff ?_
  have up := hG.matrixGtIndicatorBase h j.le_succ
  rw [P.2, P₁.2, sh _ up.1.eqv up.2.1, g₀, g₁, finrankLeTotalDegree, finrankLeTotalDegree, zModIdentity_4, zModIdentity_11, zModEqFinsupp,
    zModEqFinsupp, zModIdentity_8, map_natCast, outPrime]
theorem Lift.mono (hq : O.Lift ϱ γ q) (hq' : O.Lift realInProof_38 γ' q') (hLamBound_3 : ϱ ≤ realInProof_38)
    (hγ : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le q q' := fun L L' hL => by
  simpa using hq.mvPolynomialDvdAeval h hG hq' hLamBound_3 1 (by simpa using O.Z.finsuppIdentity_11 hq.isBoundedWeight hq'.isBoundedWeight hγ) hL
theorem liftGtAdd (O : LiftingModel D η l G) (ϱ : ℝ≥0) :
    O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.liftInProof_2 h hG).smul h hG ϱ
theorem Lift.shift (hq : O.Lift ϱ γ q) (hLamBound_3 : ϱ ≤ realInProof_38) {L L'} (hL : IsUniformLocal (pairVariables L L')) :
    q (fun ω => L ω + p * L' ω) ⊞₂ realInProof_38 • G.up (j + 1) L' =
      q L ⊞₂ realInProof_38 • G.up (j + 1) L' := by
  simpa [nsmul_eq_mul] using hq.mvPolynomialDvdAeval h hG (O.liftGtAdd h hG realInProof_38) hLamBound_3 p (by simp) hL
private theorem Lift.adjoinLeSubmodule (hq : O.Lift ϱ γ q) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1)))
    (a b c d : ZMod (p ^ (j + 1))) (hE : IsUniformLocal (pairVariables E₁ E₂)) (hb : digitAt p 0 b = 0)
    (hu : IsUnit (a * d - b * c)) {F₁ F₂} (h₁ : F₁ = fun ω => a * E₁ ω + b * E₂ ω)
    (h₂ : F₂ = fun ω => c * E₁ ω + d * E₂ ω) :
    q F₁ ⊞₂ ϱ • G.up (j + 1) F₂ = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂ := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have up := hG.matrixGtIndicatorBase h j.le_succ
  have totalDegreeEqElim := zModIdentity_8 (p := p) (j := j)
  have hd := (isUnitIffZMod _).1 hu
  rw [totalDegreeEqElim, map_sub, map_mul, map_mul, ← totalDegreeEqElim b, hb, zero_mul, sub_zero, ← totalDegreeEqElim, ← totalDegreeEqElim] at hd
  obtain ⟨u, rfl⟩ := (isUnitIffZMod a).2 (left_ne_zero_of_mul hd)
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℕ, (m : ZMod (p ^ (j + 1))) = ↑u⁻¹ * b ∧ (m : ZMod p) = 0 := by
    refine ⟨_, ZMod.natCast_zmod_val _, ?_⟩
    have := totalDegreeEqElim (↑u⁻¹ * b)
    rw [map_mul, ← totalDegreeEqElim b, hb, mul_zero] at this
    simpa [digitAt] using this
  obtain ⟨w, hw⟩ : IsUnit (d - c * m) := (isUnitIffZMod _).2 (by
    rw [totalDegreeEqElim, map_sub, map_mul, map_natCast, hm', mul_zero, sub_zero, ← totalDegreeEqElim]
    exact right_ne_zero_of_mul hd)
  have hEImpl := hE.addGt (m • ·)
  have hW : IsUniformLocal (pairVariables (fun ω => (w : ZMod (p ^ (j + 1))) * E₂ ω) fun ω => E₁ ω + m • E₂ ω) :=
    hEImpl.swap.mvPolynomialDvdAeval fun _ => Units.mulLeft w
  have e₁ : F₁ = fun ω => ↑u * (E₁ ω + m • E₂ ω) := h₁.trans (funext fun ω => by
    rw [nsmul_eq_mul, hm]
    linear_combination (-(b * E₂ ω)) * u.mul_inv)
  have e₂ : F₂ = fun ω => ↑w * E₂ ω + c.val • (E₁ ω + m • E₂ ω) := h₂.trans (funext fun ω => by
    rw [nsmul_eq_mul, nsmul_eq_mul, hw, ZMod.natCast_zmod_val]
    ring)
  rw [e₁, e₂, hq.mvPolynomialIdentity h hG u hEImpl.computableGt, boxMidIdentityEq (q fun ω => E₁ ω + m • E₂ ω),
    Le.valuationLeSize (up.1.eqv.smul ϱ) hq.isCenteredEquivariant.eqv
      ((O.liftGtAdd h hG ϱ).mono h hG hq le_rfl fun _ _ => zero_le) _ hW,
    up.2.2.2.1 w E₂ hE.snd, boxMidIdentityEq (ϱ • G.up (j + 1) E₂)]
  exact hq.mvPolynomialDvdAeval h hG (O.liftGtAdd h hG ϱ) le_rfl m (by rw [hm', zero_smul, add_zero]) hE
theorem Lift.onePointInfty_4 (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : IsUniformLocal (pairVariables E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (s : OnePoint (ZMod p))
    (hs : match s with
      | OnePoint.infty => digitAt p 0 (g 0 0) = 0
      | (s : ZMod p) => digitAt p 0 (g 0 1) = s * digitAt p 0 (g 0 0)) :
    q (natDegreeNeEval (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (natDegreeNeEval (g 1) ![E₁, E₂]) =
      lab q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ s := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hd := (Matrix.isUnit_iff_isUnit_det (A := g)).1 hg
  rw [Matrix.det_fin_two] at hd
  rw [addIdentity_107, addIdentity_107]
  cases s using OnePoint.rec with
  | infty =>
    exact hq.adjoinLeSubmodule h hG E₂ E₁ (g 0 1) (g 0 0) (g 1 1) (g 1 0) hE.swap hs
      (by convert hd.neg using 1; ring) (funext fun ω => by ring) (funext fun ω => by ring)
  | coe s =>
    refine hq.adjoinLeSubmodule h hG (fun ω => E₁ ω + (s.val : ZMod (p ^ (j + 1))) * E₂ ω) E₂ (g 0 0)
      (g 0 1 - s.val * g 0 0) (g 1 0) (g 1 1 - s.val * g 1 0) (hE.addGt (s.val * ·)) ?_
      (by convert hd using 1; ring) (funext fun ω => by ring) (funext fun ω => by ring)
    rw [zModIdentity_8, map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, ← zModIdentity_8,
      ← zModIdentity_8]
    exact sub_eq_zero.2 hs
set_option linter.unusedSectionVars false in
theorem Lift.spanGtIndicatorIdentity (hq : O.Lift ϱ γ q) (hq' : O.Lift realInProof_38 γ' q') {L L'} (hL : IsUniformLocal (pairVariables L L')) :
    IntegrableDoubleFactorialCondition (q L) ∧ IntegrableDoubleFactorialCondition (q L ⊞₂ q' L') := by
  have hp : 3 ≤ p := by have := h.seven_le; omega
  set hZeroGe_2 := ![liftDigitWeight η l j ϱ γ, liftDigitWeight η l j realInProof_38 γ']
  have hγ : ∀ α i, IsBoundedWeight p (hZeroGe_2 α i) :=
    Fin.forall_fin_two.2 ⟨exactsConst hq.isBoundedWeight, exactsConst hq'.isBoundedWeight⟩
  refine ⟨(IsAsymptotic.zMod_3 hL.computableGt hp (hγ 0) (hq.isAsymptotic_digitFiltration L hL.computableGt)).2, ?_⟩
  have xs : ∀ α, IsAsymptotic (truncEntropySum W (j + 1) (![L, L'] α)) (![q L, q' L'] α)
      (digitFiltration D (j + 1) (hZeroGe_2 α) (![L, L'] α)) :=
    Fin.forall_fin_two.2 ⟨hq.isAsymptotic_digitFiltration L hL.computableGt, hq'.isAsymptotic_digitFiltration L' hL.snd⟩
  have fx : ∀ α, IsFixedByStabilizer (![L, L'] α) (![q L, q' L'] α) :=
    Fin.forall_fin_two.2 ⟨hq.isCenteredEquivariant.eqv.aevalEqU hL.computableGt, hq'.isCenteredEquivariant.eqv.aevalEqU hL.snd⟩
  have one : ∀ α, natDegreeNeEval ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      ![L, L'] α := fun α => funext fun ω => by simp [natDegreeNeEval, Matrix.one_apply]
  have hSubmoduleZModIdentity_11 : ∀ α i, submoduleZMod_14 i ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      digitAt p i ∘ ![L, L'] α := fun α i => funext fun ω => by
    simp [submoduleZMod_14, natDegreeNeEval, Matrix.one_apply, apply_ite (digitAt p 0), zModIdentity_8]
  have isOpenMemTarget := chartImpl (D := D) hL.finTwoArrowEquivFinCasesGt 1 isUnit_one hZeroGe_2 hγ ![q L, q' L']
    (fun α => by rw [one]; exact fx α) (fun α => by rw [one]; exact xs α) hp
  simp only [hSubmoduleZModIdentity_11] at isOpenMemTarget
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun a : Fin 2 × Fin (j + 1) => digitAt p a.2 ∘ ![L, L'] a.1)
    hL.zModGt_9
  have sub := D.spanGtIndicatorIdentity hp (E := fun a : Fin 2 × Fin (j + 1) => digitAt p a.2 ∘ ![L, L'] a.1)
    hL.zModGt_9 (fun a => hZeroGe_2 a.1 a.2) fun a => hγ _ _
  rw [flat.spanIdentity_15 fun a => mem _ a (hγ _ _)] at sub
  rw [spanIdentity fun α _ => flat.spanIdentity_38 fun i hi => mem _ (α, ⟨i, hi⟩) (hγ α i),
    spanIdentity_34 (zero_ne_one (α := Fin 2)) (fun α _ => by fin_cases α <;> simp)
      (by simp)] at isOpenMemTarget
  rw [IntegrableDoubleFactorialCondition] at sub ⊢
  rwa [← isOpenMemTarget.castGtNeSec.1, ← isOpenMemTarget.castGtNeSec.2.1] at sub
end LiftingModel

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
