import P.SiegelModularVarieties.AnalyticDiscs.HcoordEach
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd AnalyticOnNhdBallMapsToKroneckerData BoundCondition InrInlCondition_2 FamImpl SubGenBotBotMemCases Eqv mulAutConj)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open SiegelModularVarieties.GaloisOrbitLemmas.G

theorem mulIdentity_32 {𝔥 : Lie g} {x : matrixSymplecticGroup g ℚ} (h : ∀ A ∈ 𝔥, A * x = x * A) {Y : matrixSymplecticGroup g ℝ} (hY : Y ∈ submoduleInProof_2 𝔥) :
    Y * matrixInProof_4 x = matrixInProof_4 x * Y :=
  sub_eq_zero.1 (vMembership_3 (U := 𝔥.toSubmodule) (LinearMap.mulRight ℝ (matrixInProof_4 x) - LinearMap.mulLeft ℝ (matrixInProof_4 x)) ⊥
    (fun A hA => sub_eq_zero.2 ((mulIdentity_4 A x).symm.trans ((congrArg matrixInProof_4 (h A hA)).trans (mulIdentity_4 x A)))) Y hY)

theorem divEqInvMulNormDiv {m n : Type} {q N : ℕ} {z : Matrix m n ℤ} (hq : 0 < q) (h : ∀ i j, |z i j| ≤ N) {X : ℝ} (hX : (N : ℝ) ≤ X) :
    Bd (X ^ 1) (idealEqFinrank (algebraMapIdentity_5 q z)) := fun i j => by
  have e : idealEqFinrank (algebraMapIdentity_5 q z) i j = (z i j : ℂ) / q := by simp [idealEqFinrank, algebraMapIdentity_5, div_eq_inv_mul]
  rw [e, norm_div, Complex.norm_intCast, Complex.norm_natCast, pow_one]
  refine (div_le_self (abs_nonneg _) (by exact_mod_cast hq)).trans (le_trans ?_ hX)
  exact_mod_cast h i j

theorem coeffIdentity_3 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (adm : SubringSubalgebraCondition_7) (logLeFinrank : BinaryPolynomialTopCondition) (singleSubmoduleIdentity : LieSubmoduleCondition_3) : C2Impl := by
  intro g r
  obtain ⟨e₁, h₁⟩ := singleSubmoduleIdentity g r
  obtain ⟨e₂, h₂⟩ := logLeFinrank (idealMvPowerSeries_2 g) (Fin r)
  obtain ⟨e₃, h₃⟩ := logLeFinrank (Fin r) (Fin r)
  obtain ⟨e₄, h₄⟩ := powBoundInProof_26 (Fintype.card (idealMvPowerSeries_2 g) + Fintype.card (Fin r)) 0
  refine ⟨(1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) * 21, ?_⟩
  rintro B ε N q v₀ s₀ 𝔥 U L 𝔮 T₀ γ hB hN ⟨hq, hNatDegreeBound, hs₀, hvImpl, hs, ht, hj, -, sU, linearMapFstAdd⟩ h0 hγ ⟨⟨hT₁, -, rangeInProof_5, -⟩, valuationBound_4⟩ hA hcomm hε hsmImpl
  obtain ⟨P, p1, p2, p3Impl⟩ := h₁ 𝔥 U _ B hB hA rangeInProof_5 ht.2.2.1
  have up : ∀ k ≤ 1 + e₁ + 2 * e₂ + 2 * e₃ + e₄, B ^ k ≤ B ^ (1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) :=
    fun k hk => pow_le_pow_right₀ (by linarith) hk
  have n2Impl : ∀ e : ℕ, ((N : ℝ) + 2) ^ e ≤ B ^ (2 * e) := fun e => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) e
  have x1 := up 1 (by omega)
  have x2Impl := up e₁ (by omega)
  have powBoundInProof_2 := (n2Impl e₂).trans (up _ (by omega))
  have powBoundInProof_8 := (n2Impl e₃).trans (up _ (by omega))
  have valuePos_6 := (h₄ B hB).trans (up _ (by omega))
  rw [pow_mul] at hsmImpl
  rw [pow_one] at x1
  rw [pow_zero, mul_one] at valuePos_6
  generalize B ^ (1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) = X at x1 x2Impl powBoundInProof_2 powBoundInProof_8 valuePos_6 hsmImpl
  have hX : 2 ≤ X := hB.trans x1
  have hg : (Fintype.card (idealMvPowerSeries_2 g) : ℝ) ≤ X := le_trans (le_add_of_nonneg_right (by positivity)) valuePos_6
  have hr : (Fintype.card (Fin r) : ℝ) ≤ X := le_trans (le_add_of_nonneg_left (by positivity)) valuePos_6
  have hg' : (g : ℝ) ≤ X := le_trans (by simp) hg
  have hqX : (q : ℝ) ≤ X := le_trans (by exact_mod_cast hNatDegreeBound) (hN.trans x1)
  have small : ∀ k ≤ 20, ¬ 1 ≤ X ^ k * ε := fun k hk h => by
    have a1 := mul_le_mul_of_nonneg_right ((powBoundInProof_238 hX k).trans
      (pow_le_pow_right₀ (by linarith) (show k + 1 ≤ 21 by omega))) hε
    linarith
  have hc : (algebraMapIdentity_5 q s₀).IsSymm := (hs₀.map _).smul _
  have ad := adm g r _ _ 𝔥 U L 𝔮 hc ht hj
  have hfb := fun T (hT : MvPowerSeriesMonomialCondition B T) => hcoordEach_8 hX hg hr (P := fun j k => idealEqFinrank (P j k)) (T := T)
    (fun j k a b => by
      have : ‖idealEqFinrank (P j k) a b‖ = ‖P j k a b‖ := by simp [idealEqFinrank, ← Rat.norm_cast_real]
      rw [this, pow_one]
      exact ((p3Impl j k).1 a b).trans x2Impl)
    (divEqInvMulNormDiv hq hvImpl (hN.trans x1)) (divEqInvMulNormDiv hq hs (hN.trans x1)) (xLePow hT.2.1 (by rwa [pow_one]))
  have hem := hcoordEach_9 (fun j k => idealEqFinrank (P j k)) (idealEqFinrank (algebraMapIdentity_5 q v₀)) (idealEqFinrank (algebraMapIdentity_5 q s₀))
  have hI : subalgebraInProof ((q : ℚ) • algebraMapIdentity_5 q v₀) := by
    rw [algebraMapIdentity_5, smul_inv_smul₀ (Nat.cast_ne_zero.2 hq.ne')]
    exact subalgebraInProof.map v₀
  generalize algebraMapIdentity_5 q v₀ = b₀ at ad hfb hem hI
  generalize algebraMapIdentity_5 q s₀ = c₀ at ad hfb hem
  have ge := fun T (hT : T ∈ detEqUniv g r) (h : SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 (rankLeMinpoly T)) =>
    aMemIntermediateField l1 maxLeMaxRightMap hT P (fun j k => mulIdentity_32 (p3Impl j k).2 h.2.2) (idealEqFinrank b₀) (idealEqFinrank c₀)
  have aMembership : ∀ x, subringInProof_161 (fun j k => idealEqFinrank (P j k)) (idealEqFinrank x) = idealEqFinrank (matrixInProof_44 P x) := fun x => (matrixIdentity_157 (Rat.castHom ℂ) P x).symm
  have fix : ∀ y ∈ submoduleMatrix_6 ℂ U, subringInProof_161 (fun j k => idealEqFinrank (P j k)) y = y := fun y hy => sub_eq_zero.1
    (vMembership_3 (subringInProof_161 (fun j k => idealEqFinrank (P j k)) - LinearMap.id) ⊥
      (fun x hx => sub_eq_zero.2 ((aMembership x).trans (congrArg idealEqFinrank (p2 x hx)))) y hy)
  have finrankBound_4 : ∀ y, subringInProof_161 (fun j k => idealEqFinrank (P j k)) y ∈ submoduleMatrix_6 ℂ U := fun y =>
    vMembership_3 _ _ (fun x _ => (aMembership x).symm ▸ submoduleMatrixMembership ℂ (p1 x)) y (yMemSubmoduleMatrix_2 y)
  have comapIffValuation : ∀ v : OptimalSubvarieties.subringInProof_9 g r ℝ, matrixInProof_12 (v - matrixInProof_4 b₀) = matrixInProof_12 v - idealEqFinrank b₀ := fun v => by rw [matrixIdentity_98, matrixCast_2]
  have cS : ∀ (c : subalgebraInProof_3 r ℚ) (b : OptimalSubvarieties.subringInProof_9 g r ℚ) (v : OptimalSubvarieties.subringInProof_9 g r ℝ),
      matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) v) = idealEqFinrank c + (2 : ℂ)⁻¹ • subringSubalgebra ℂ (idealEqFinrank b) (matrixInProof_12 v) := fun c b v => by
    rw [addGt_13, matrixIdentity_155, matrixCast_2, ← matrixCast_2 b, show matrixInProof_12 (bkImpl (matrixInProof_4 b) v) = bkImpl (matrixInProof_12 (matrixInProof_4 b)) (matrixInProof_12 v) from matrixMapSubEq ofRealHom _ _]
    push_cast
    rfl
  have uniformBounds_57 : ∀ T, OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T → hcoordEach (fun j k => idealEqFinrank (P j k)) (idealEqFinrank b₀) T = 0 ∧
      NumberFieldLamCondition (fun j k => idealEqFinrank (P j k)) (idealEqFinrank b₀) (idealEqFinrank c₀) T ∈ submoduleMatrix_6 ℂ L := fun T hT => by
    obtain ⟨a1, a2, a3⟩ := (ad T hT.1).1 hT
    have a4Impl := matrixMemSubmoduleMatrix_4 a2
    rw [comapIffValuation] at a4Impl
    rw [cS] at a3
    obtain ⟨g1, g2⟩ := ge T hT.1 a1
    obtain ⟨f, hf⟩ := g2 (fix _ a4Impl)
    exact ⟨by rw [g1, fix _ a4Impl, sub_self, Matrix.mul_zero],
      hf ▸ sub_mem a3 (Submodule.smul_mem _ _ (matrixMemSubmoduleMatrix_2 ht.2.2.2 a4Impl (finrankBound_4 f)))⟩
  obtain ⟨hPQ, γ₀, b, c, linkInProof_2, eγ⟩ := (prodEqMul g r).2.2.1 γ hγ
  have hspImpl := ((l2Impl g).2.1 γ₀).1
  have hcs : ((2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ)).IsSymm := by
    obtain ⟨γ', -, b', c', hc', e⟩ := (((prodEqMul g r).1 ℚ).1 _).1 hPQ
    rw [eγ] at e
    obtain ⟨-, e1, -, e2⟩ := fromBlocks_inj.1 ((reindex _ _).injective e)
    have e3Impl := (fromBlocks_inj.1 e2).2.1
    rw [(fromCols_inj e1).2, sub_left_inj] at e3Impl
    rwa [e3Impl]
  have hb := subalgebraInProof.map b
  have hCIdentity_3 := subalgebraInProof.map c
  have hSubalgebraIdentity_14 : subalgebraInProof (derivationInProof γ₀.1) := subalgebraInProof.map γ₀.1
  rw [← linkInProof_2] at hcomm
  generalize b.map (Int.cast : ℤ → ℚ) = b₁ at eγ hb
  generalize c.map (Int.cast : ℤ → ℚ) = c₁ at eγ hCIdentity_3 hcs
  generalize derivationInProof γ₀.1 = γ₁ at eγ hspImpl hSubalgebraIdentity_14 hcomm
  obtain ⟨z0, logDetEqMax, -⟩ := (maxLeMaxRightMap g r).1 T₀ h0.1
  have e1 := ((maxLeMaxRightMap g r).2.1 (rankLeMinpoly T₀) h0.1.2 (morGt T₀) _ logDetEqMax).2.2.2.2 γ₁ hspImpl b₁ _ hcs
  rw [z0, ← eγ, ← (l2Impl (g + r)).1] at e1
  have hsy : (ssImpl T₀ + matrixInProof_12 (matrixInProof_4 ((2 : ℚ)⁻¹ • c₁) + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b₁) (toR γ₁ * morGt T₀))).IsSymm := by
    refine logDetEqMax.add (IsSymm.map ((hcs.map _).add (IsSymm.smul ?_ _)) _)
    simp only [Matrix.IsSymm, bkImpl, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  obtain ⟨-, -, ev, mvPolynomialSubring, -⟩ := (maxLeMaxRightMap g r).2.1 _ (((l2Impl g).2.2.2 γ₁ hspImpl).2 (rankLeMinpoly T₀) h0.1.2).1 (toR γ₁ * morGt T₀ + matrixInProof_4 b₁) _ hsy
  rw [← e1] at ev mvPolynomialSubring
  generalize arithmeticActionImpl γ.1 T₀ = T₁ at ev mvPolynomialSubring hT₁ rangeInProof_5 valuationBound_4 hA
  obtain ⟨-, a2, a3⟩ := (ad T₀ h0.1).1 h0
  have hu : matrixInProof_4 γ₁ * (morGt T₀ - matrixInProof_4 b₀) ∈ submoduleMatrix_6 ℝ U := by
    refine vMembership_3 ⟨⟨fun y => matrixInProof_4 γ₁ * y, Matrix.mul_add _⟩, fun a y => Matrix.mul_smul _ a y⟩ _ (fun x hx => ?_) _ a2
    have : γ₁ * x = matrixInProof_44 P (γ₁ * x) := by
      conv_lhs => rw [← p2 x hx]
      simp only [matrixInProof_44, Matrix.mul_sum, ← Matrix.mul_assoc, hcomm _ (p3Impl _ _).2]
    change matrixInProof_4 γ₁ * matrixInProof_4 x ∈ _
    rw [← mulIdentity_4, this]
    exact submoduleMatrixMembership ℝ (p1 _)
  have hv1 : morGt T₁ - matrixInProof_4 b₀ = matrixInProof_4 γ₁ * (morGt T₀ - matrixInProof_4 b₀) + matrixInProof_4 (γ₁ * b₀ + b₁ - b₀) := by
    rw [ev, matrixIdentity_172, matrixIdentity_101, mulIdentity_4, Matrix.mul_sub]
    change matrixInProof_4 γ₁ * morGt T₀ + _ - _ = _
    abel
  obtain ⟨g1, g2⟩ := ge T₁ hT₁ hA
  have hb' : γ₁ * b₀ + b₁ - b₀ ∈ U := by
    by_contra hn
    obtain ⟨l, hLogNonnegIdentity, hOutIdentity, hAbsLeIdentity_2⟩ := (h₂ N).2 U _ sU hn
    have d := oneLeMatrix l _ q hq (by
      rw [smul_sub, smul_add, ← Matrix.mul_smul]; exact ((hSubalgebraIdentity_14.mul hI).add (hb.smul q)).intermediateFieldGt hI) hOutIdentity
    generalize γ₁ * b₀ + b₁ - b₀ = b' at hv1 d
    rw [← comapIffValuation, hv1, addGt_13, map_add, fix _ (matrixMemSubmoduleMatrix_4 hu), matrixCast_2, aMembership, add_sub_add_left_eq_sub, ← subIdentity_18, ← matrixCast_2] at g1
    have s1 := matrixInProof_501 maxLeMaxRightMap (τ := rankLeMinpoly T₁) hT₁.2 (matrixInProof_4 (b' - matrixInProof_44 P b')) hX hg' (by positivity) (xLePow rangeInProof_5 x1) (η := X ^ 10 * ε) fun i j =>
      g1 ▸ valuationBound_4 _ _ (hem.1 i j) (fun T hT => (hfb T hT).1 i j) fun T hT => by rw [(uniformBounds_57 T hT).1]; rfl
    have s2 := matrixLePow_18 hX (by positivity) hg hr (xLePow hLogNonnegIdentity powBoundInProof_2) s1
    rw [matrixCast_2, subIdentity_18, map_sub, matrixIdentity_414 l (matrixInProof_44 P b'), hAbsLeIdentity_2 _ (p1 _), Rat.cast_zero, sub_zero] at s2
    exact small 17 (by norm_num) (d.trans ((mul_le_mul hqX s2 (norm_nonneg _) (by linarith)).trans (le_of_eq (by ring))))
  have hv2Impl : morGt T₁ - matrixInProof_4 b₀ ∈ submoduleMatrix_6 ℝ U := hv1 ▸ add_mem hu (submoduleMatrixMembership ℝ hb')
  refine (ad T₁ hT₁).2 ⟨hA, hv2Impl, ?_⟩
  have a4Impl := matrixMemSubmoduleMatrix_4 hv2Impl
  have ackBound_2 := matrixMemSubmoduleMatrix_2 ht.2.2.2 (p := idealEqFinrank (γ₁ * b₀ + b₁ - b₀)) (submoduleMatrixMembership ℂ hb') (matrixMemSubmoduleMatrix_4 hu)
  rw [comapIffValuation] at a4Impl
  obtain ⟨f, hf⟩ := g2 (fix _ a4Impl)
  rw [cS] at a3 mvPolynomialSubring ⊢
  have hJImpl : (idealEqFinrank γ₁)ᵀ * J (Fin g) ℂ * idealEqFinrank γ₁ = J (Fin g) ℂ := by
    have := congrArg idealEqFinrank (SymplecticGroup.mem_iff'.1 hspImpl)
    rwa [castEqMatrix, castEqMatrix, show idealEqFinrank (J (Fin g) ℚ) = J (Fin g) ℂ from castInProof_5 (Rat.castHom ℂ)] at this
  have rNeEval : ∀ p p' : OptimalSubvarieties.subringInProof_9 g r ℚ, idealEqFinrank (subringSubalgebra ℚ p p') = subringSubalgebra ℂ (idealEqFinrank p) (idealEqFinrank p') := matrixMapSubEq (Rat.castHom ℂ)
  have key : ssImpl T₁ - (idealEqFinrank c₀ + (2 : ℂ)⁻¹ • subringSubalgebra ℂ (idealEqFinrank b₀) (matrixInProof_12 (morGt T₁))) =
      ssImpl T₀ - (idealEqFinrank c₀ + (2 : ℂ)⁻¹ • subringSubalgebra ℂ (idealEqFinrank b₀) (matrixInProof_12 (morGt T₀))) +
      (2 : ℂ)⁻¹ • subringSubalgebra ℂ (idealEqFinrank (γ₁ * b₀ + b₁ - b₀)) (matrixInProof_12 (matrixInProof_4 γ₁ * (morGt T₀ - matrixInProof_4 b₀))) +
      idealEqFinrank ((2 : ℚ)⁻¹ • (c₁ + subringSubalgebra ℚ b₁ (γ₁ * b₀) - subringSubalgebra ℚ b₀ (γ₁ * b₀ + b₁))) := by
    rw [mvPolynomialSubring, ev, show toR γ₁ = matrixInProof_4 γ₁ from rfl]
    simp only [addGt_13, matrixIdentity_25, matrixIdentity_98, matrixCast_2, addIdentity_227, subIdentity_18, castEqMatrix, matrixSubIdentityEq, rNeEval, Matrix.mul_sub, map_add, map_sub,
      LinearMap.add_apply, LinearMap.sub_apply, mulIdentity_177 hJImpl, valueEqZero_72, Rat.cast_inv, Rat.cast_ofNat]
    module
  have ackBound_3 := add_mem a3 (Submodule.smul_mem _ (2 : ℂ)⁻¹ ackBound_2)
  rw [key] at hf ⊢
  refine add_mem ackBound_3 (submoduleMatrixMembership ℂ ?_)
  by_contra hn
  obtain ⟨l, hLogNonnegIdentity, hOutIdentity, hAbsLeIdentity_2⟩ := (h₃ N).2 L _ linearMapFstAdd hn
  have d := oneLeMatrix l _ (2 * (q * q)) (by positivity) (by
    have := (((hCIdentity_3.smul q).smul q).add ((subalgebraSubringSubalgebra hb (hSubalgebraIdentity_14.mul hI)).smul q)).intermediateFieldGt (subalgebraSubringSubalgebra hI ((hSubalgebraIdentity_14.mul hI).add (hb.smul q)))
    convert this using 1
    simp only [Matrix.mul_smul, map_add, map_smul, LinearMap.smul_apply]
    push_cast
    module) hOutIdentity
  have s2 := valuationBound_4 _ (X ^ 3 * X ^ 14) (hem.2.degreeOfEqMinpoly l)
    (fun T hT => matrixLePow_18 hX (by positivity) hr hr (xLePow hLogNonnegIdentity powBoundInProof_8) (hfb T hT).2) fun T hT => matrixEqZero_65 hAbsLeIdentity_2 _ (uniformBounds_57 T hT).2
  rw [hf, map_sub, map_add, matrixEqZero_65 hAbsLeIdentity_2 _ ackBound_3, matrixEqZero_65 hAbsLeIdentity_2 _ (Submodule.smul_mem _ _ (matrixMemSubmoduleMatrix_2 ht.2.2.2 a4Impl (finrankBound_4 f))),
    zero_add, sub_zero] at s2
  refine small 20 le_rfl (d.trans ((mul_le_mul (b := X * (X * X)) ?_ s2 (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))))
  push_cast
  gcongr

end OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
