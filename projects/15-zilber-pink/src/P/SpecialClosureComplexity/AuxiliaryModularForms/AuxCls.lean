import P.SpecialClosureComplexity.AuxiliaryModularForms.LogLeAdd
import P.SpecialClosureComplexity.AuxiliaryModularForms.SubgroupEvalAlgHom
set_option autoImplicit false
noncomputable section

namespace PureShimura.IsAlgebraicSubringCondition_2.Q
open Matrix Complex PureShimura.Z.subringInProof
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction subringInProof ValuationLamCondition MatrixTranslateIsSymmPhaseCases isAlgebraicIff)
open W (aevalIff_2 CardCondition)
open SpecialClosureComplexity (submoduleInProof_31 AtTopHQCondition SubfieldIntermediateFieldCondition)

def mvPolynomialPowerSeries {R : Type} [CommSemiring R] (c : ℕ) (U : R) : R :=
  U * (4 * U ^ 2 * U + (U * ((4 * U ^ 2) ^ c + 4 * U ^ 2 * (3 * U)) + 4 * U ^ 2 * U)) * U
def ptsImage {R : Type} [CommSemiring R] (w P : R) : R := (1 + ((1 + w) * P + w)) * P + ((1 + w) * P + w)
open Classical in
def pts {D₀ D : Dt} (A : Finset (submoduleInProof_31 D₀ D)) (s t : Finset (FlipCondition D₀.n ℚ)) (u : MatrixMvPolynomialCondition D₀.n ℝ) : Finset (MatrixMvPolynomialCondition D.n ℝ) :=
  (A ×ˢ s ×ˢ t).image fun q => aevalIff_2 (q.1 * q.2.1 * q.2.2) u
theorem ptsIff {D₀ D : Dt} {A : Finset (submoduleInProof_31 D₀ D)} {s t u b} :
    b ∈ pts A s t u ↔ ∃ α ∈ A, ∃ g ∈ s, ∃ g' ∈ t, aevalIff_2 (α * g * g') u = b := by
  classical
  exact Finset.mem_image.trans ⟨fun ⟨q, m, e⟩ => let ⟨a, c⟩ := Finset.mem_product.1 m
    ⟨_, a, _, (Finset.mem_product.1 c).1, _, (Finset.mem_product.1 c).2, e⟩, fun ⟨α, a, g, c, g', d, e⟩ =>
      ⟨(α, g, g'), Finset.mem_product.2 ⟨a, Finset.mem_product.2 ⟨c, d⟩⟩, e⟩⟩
theorem ptsLeCard {D₀ D : Dt} (A : Finset (submoduleInProof_31 D₀ D)) (s t u) : (pts A s t u).card ≤ A.card * (s.card * t.card) := by
  classical
  exact Finset.card_image_le.trans_eq (by rw [Finset.card_product, Finset.card_product])
theorem logBound_20 {U n k' w₁ w₂ J T r : ℝ} {c : ℕ} (U2Impl : 2 ≤ U) (J0Impl : 0 < J) (mvPolynomialInProof : 0 ≤ k') (a1 : 0 ≤ w₁) (a2 : 0 ≤ w₂) (powerSeries : 0 ≤ T)
    (tendstoGtAtTop : 0 ≤ r) (hn : n ≤ U) (hk : k' ≤ J * (4 * U ^ 2)) (h1 : w₁ ≤ U) (h2 : w₂ ≤ U) (hT : T ≤ U) (hr : r ≤ U) :
    n * (k' * w₂ + (w₁ * (J * (4 * U ^ 2) ^ c + k' * (U + 2 * r)) + k' * U)) * T < J * (⌊mvPolynomialPowerSeries c U⌋₊ + 1) :=
  calc _ ≤ U * (J * (4 * U ^ 2) * U + (U * (J * (4 * U ^ 2) ^ c + J * (4 * U ^ 2) * (U + 2 * U)) + J * (4 * U ^ 2) * U)) * U := by
        gcongr
    _ = J * mvPolynomialPowerSeries c U := by rw [mvPolynomialPowerSeries]; ring
    _ < _ := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) J0Impl

theorem auxCls_2 (S : EvenAevalIdentityValuationData) : AuxiliaryModularForms.SubgroupCondition_6 S := by
  intro mvPolynomialAddBound aux addIdentityMatrix compContinuousWithinAt_2 pl lp cls derivationMvPolynomial D₀ cr n
  classical
  by_cases al : AlgImpl (S.C D₀)
  swap
  · exact ⟨0, fun _ X _ _ _ _ _ x _ _ _ _ _ _ _ _ _ _ _ _ pxImpl => (al ⟨x, pxImpl.1.1, X, cardCondition_12 pxImpl.1.1 pxImpl.2.1⟩).elim⟩
  obtain ⟨c₁, mvPolynomialAddBound⟩ := mvPolynomialAddBound D₀ cr al n
  obtain ⟨c₂, aux⟩ := aux n
  obtain ⟨c₃, lp⟩ := lp D₀ cr
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨hAuxInProof_5, -⟩, -⟩, -⟩ := cr
  obtain ⟨e, he⟩ : ∃ e : ℕ, ∀ U : ℝ, 2 ≤ U → (4 * U ^ 2 + U + ptsImage U (mvPolynomialPowerSeries c₂ U + 1)) ^ c₂ ≤ U ^ e := by
    refine (polynomialLePow ((4 * .X ^ 2 + .X + ptsImage .X (mvPolynomialPowerSeries c₂ .X + 1)) ^ c₂)).imp fun e h U q => le_of_eq_of_le ?_ (h U q)
    simp only [ptsImage, mvPolynomialPowerSeries, map_pow, map_add, map_mul, map_one, Polynomial.aeval_X,
      show Polynomial.aeval U (4 : Polynomial ℕ) = 4 from map_natCast _ 4,
      show Polynomial.aeval U (3 : Polynomial ℕ) = 3 from map_natCast _ 3]
  replace cls := cls D₀
  generalize 2 * D₀.n ^ 2 = a at cls
  refine ⟨(2 * a + 4 + 1) * (c₁ + a + c₃ + 1) * e, ?_⟩
  intro D X Γ M A 𝒢 k x y x' p p' v v' E Z d R s0 subgroupInProof_5 pxImpl pyImpl hUnitsIdentity_3 _ cp hX st st' differentiableOnIdentity subtypeEqIdeal
  obtain ⟨sD, totalDegreeIffEval, lv, logLeSubmodule, valueEqZero_22, submoduleSubfield_3, ι, Y₀, hSubmoduleSubfieldNatural, naturalInProof_2, hA⟩ := id s0
  have arithmeticEqPow : ∀ q, M.Coprime q → subringInProof q (M ^ 3) := fun q c =>
    ⟨pow_pos lv.1 3, lv.2.1.trans (dvd_pow_self M three_ne_zero), c.pow_left 3⟩
  have iffSubringSubMembership := arithmeticEqPow p (Nat.coprime_mul_iff_right.1 cp).1
  have hSubringEqPowPos := arithmeticEqPow p' (Nat.coprime_mul_iff_right.1 cp).2
  have subalgebraInProof_4 := ePosInProof_2 st
  obtain ⟨SubmonoidSubmoduleCondition, ZX⟩ : (E : ℝ) ≤ X ∧ (Z : ℝ) ≤ X := by
    constructor <;> linarith [E.cast_nonneg (α := ℝ), Z.cast_nonneg (α := ℝ), p.cast_nonneg (α := ℝ), p'.cast_nonneg (α := ℝ)]
  obtain ⟨baseVarIntVar, s₁, n₁, m₁, e₁⟩ := cls p E _ v.hp.1 iffSubringSubMembership.2.2
  obtain ⟨-, s₂, n₂, m₂, e₂⟩ := cls p' E _ v'.hp.1 hSubringEqPowPos.2.2
  have fin : ∀ Q : MatrixMvPolynomialCondition D.n ℝ → Prop, (∀ α ∈ A, ∃ g ∈ s₁, ∃ g' ∈ s₂, Q (aevalIff_2 (α * g * g') x')) →
      ∃ Ξ : Finset _, R ≤ Ξ.card ∧ AtTopHQCondition D Γ Z Ξ ∧ ∀ b ∈ Ξ, Q b ∧ b ∈ pts A s₁ s₂ x' := fun Q h => by
    choose! g a g' a' q using h
    refine (subtypeEqIdeal (fun α => if α ∈ A then g α * g' α else 1 * 1) fun α => ?_).imp fun Ξ o => ⟨o.1, o.2.1, fun b m => ?_⟩
    · split_ifs with i
      exacts [addPos (m₁ (a α i)) (m₂ (a' α i)), addPos (powZeroTransLeMem subalgebraInProof_4) (powZeroTransLeMem subalgebraInProof_4)]
    · obtain ⟨α, i, rfl⟩ := o.2.2 b m
      rw [if_pos i, ← Matrix.mul_assoc]
      exact ⟨q α i, ptsIff.2 ⟨α, i, _, a α i, _, a' α i, rfl⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨α₀, a₀⟩
  · obtain ⟨Ξ, l, -, q⟩ := fin (fun _ => False) fun _ m => (Finset.notMem_empty _ m).elim
    rw [Finset.eq_empty_of_forall_notMem fun b m => (q b m).1, Finset.card_empty, Nat.le_zero] at l
    rw [l, Nat.cast_zero]
    positivity
  by_contra! factorialBound
  have mvPolynomialEqDet : ∀ (t : ℝ) (j : ℕ), 0 ≤ t → t ≤ (2 * a + 4 : ℕ) * X + 2 → j ≤ c₁ + a + c₃ + 1 →
      t ^ j ≤ (X ^ (2 * a + 4 + 1)) ^ (c₁ + a + c₃ + 1) := fun t j t0 l l' => (pow_le_pow_left₀ t0 (l.trans (by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right (uniformPoints_5 logLeSubmodule (2 * a + 4)) (show 0 ≤ X by linarith)])) j).trans
      (pow_le_pow_right₀ (one_le_pow₀ (one_le_two.trans logLeSubmodule)) l')
  rw [pow_mul, pow_mul] at factorialBound
  generalize (X ^ (2 * a + 4 + 1)) ^ (c₁ + a + c₃ + 1) = U at factorialBound mvPolynomialEqDet
  push_cast at mvPolynomialEqDet
  have mvPolynomialInr : 0 ≤ a * X := by positivity
  have ratFunc_23 : X ≤ U := (pow_one X).symm.trans_le (mvPolynomialEqDet X 1 (by linarith) (by linarith) (by omega))
  have U2Impl := logLeSubmodule.trans ratFunc_23
  have UY : U ≤ 4 * U ^ 2 := by nlinarith
  obtain ⟨r, w, z, em, logDetEqMax, ch, w₁, w₂, lw, pb⟩ := mvPolynomialAddBound D ι Y₀ sD totalDegreeIffEval hSubmoduleSubfieldNatural
  have instIsUltrametricDistMatrix : ∀ m : ℕ, m ≤ (Y₀ + 2) ^ c₁ → (m : ℝ) ≤ U := fun m l => le_trans (by exact_mod_cast l)
    (mvPolynomialEqDet (Y₀ + 2) c₁ (by positivity) (by linarith) (by omega))
  have submoduleInProof_166 := instIsUltrametricDistMatrix w (le_self_add.trans em.pos.2.2.2.2)
  have submoduleInProof_160 := instIsUltrametricDistMatrix r (le_add_self.trans em.pos.2.2.2.2)
  have hLeAddSelfIdentity_2 := instIsUltrametricDistMatrix w₂ (le_add_self.trans lw)
  replace pb : ∀ α ∈ A, ∀ g ∈ submoduleResidueField D₀ p E (M ^ 3), PbImpl ((S.C D₀).θ 3) z (α * g) w₁ w₂ U := fun α i g q => by
    obtain ⟨j, l, dg⟩ := q.2.1
    obtain ⟨b1Impl, b2Impl⟩ := denDvdMul (hA α i).1 lv.1 (hA α i).2.1 (subsemiringDep_11 q) dg
    obtain ⟨p1, p2, p3Impl, -, f, primrecGtPair, primrecGt, mulVecAddMulVecSmul⟩ := pb _ _ b1Impl b2Impl (mul_pos lv.1 dg.1)
    have := Real.log_natCast_nonneg (M * p ^ j)
    refine ⟨p1, p2, p3Impl, by linarith, f, primrecGtPair, primrecGt, fun i => generalPositionDominates (mulVecAddMulVecSmul i) (mvPolynomialEqDet _ _ (by positivity) ?_ (by omega)) fun _ _ => rfl⟩
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 lv.1.ne') (Nat.cast_ne_zero.2 dg.1.ne')]
    linarith [(Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)]
  have pXImpl : ∀ {q} {s t : Finset _} {u}, ↑s ⊆ submoduleResidueField D₀ p E (M ^ 3) → ↑t ⊆ submoduleResidueField D₀ q E (M ^ 3) → u ∈ D₀.X → ↑(pts A s t u) ⊆ D.X := fun a b c _ m => by
    obtain ⟨α, i, g, j, g', l, rfl⟩ := ptsIff.1 m
    rw [aevalIffIdentity]
    exact (pb α i g (a j)).1.2 _ ((b l).1.2 _ c)
  have oneMemPow : ↑({1} : Finset (FlipCondition D₀.n ℚ)) ⊆ submoduleResidueField D₀ p E (M ^ 3) := fun g m => Finset.mem_singleton.1 m ▸ powZeroTransLeMem subalgebraInProof_4
  obtain ⟨Ξ, hUnionEqMemUnion, i0, i1Impl, i2Impl, hProdIdentityIdentity⟩ : ∃ Ξ : Finset _, ↑Ξ ⊆ D.X ∧ A.image (aevalIff_2 · x) ⊆ Ξ ∧ pts A {1} s₁ y ⊆ Ξ ∧ pts A s₁ s₂ x' ⊆ Ξ ∧
      Real.log (1 + Ξ.card) ≤ (2 * a + 3 : ℕ) * X := ⟨A.image (aevalIff_2 · x) ∪ pts A {1} s₁ y ∪ pts A s₁ s₂ x', fun b m =>
    (Finset.mem_union.1 m).elim (fun m => (Finset.mem_union.1 m).elim (fun m => let ⟨α, i, e⟩ := Finset.mem_image.1 m
      e ▸ (hA α i).1.2.2.2.1 x pxImpl.1.1) fun m => pXImpl oneMemPow m₁ pyImpl.1.1 m) fun m => pXImpl m₁ m₂ hUnitsIdentity_3.1.1 m,
    Finset.subset_union_left.trans Finset.subset_union_left, Finset.subset_union_right.trans Finset.subset_union_left,
    Finset.subset_union_right, logLeAdd_10 logLeSubmodule submoduleSubfield_3 SubmonoidSubmoduleCondition n₁ n₂ ((Finset.card_union_le _ _).trans (add_le_add
      ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le (ptsLeCard _ _ _ _))) (ptsLeCard _ _ _ _)))⟩
  obtain ⟨s, 𝔇, β, h, addBound_2, wr⟩ := ch Ξ hUnionEqMemUnion
  have analyticAtInProof : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  push_cast at hProdIdentityIdentity
  replace addBound_2 := etaleCoordinates_3 addBound_2 (mvPolynomialEqDet _ _ (by positivity) (by linarith) (by omega))
  obtain ⟨sz, hs⟩ := cardCondition_13 addBound_2
  have hp : ∀ b ∈ A.image (aevalIff_2 · x), CardCondition (4 * U ^ 2) (s b) := fun b m => by
    obtain ⟨α, i, rfl⟩ := Finset.mem_image.1 m
    have := (pl _ _ _ _ _ _ _ _ _ _ (pb α i 1 (powZeroTransLeMem subalgebraInProof_4))).1 x pxImpl.1.1 X (by linarith)
    rw [Matrix.mul_one] at this
    exact cardCondition_3 (hs _ (hUnionEqMemUnion (i0 m)) _ (this (supIdentityEqNone em (hUnionEqMemUnion (i0 m))) (cardCondition_12 pxImpl.1.1 pxImpl.2.1)))
      (by nlinarith [mul_le_mul hLeAddSelfIdentity_2 ratFunc_23 (by linarith) (by linarith)])
  obtain ⟨K, K0, F, submoduleZMod_2, starIdentitySubEqAddNeg, signIdentity, aevalEqPolynomial, -⟩ := aux D Γ M w Ξ (4 * U ^ 2) s 𝔇 β h totalDegreeIffEval ⟨⟨r, _, z, (instIsUltrametricDistMatrix _ le_rfl).trans UY, em, logDetEqMax,
    etaleCoordinates_3 addBound_2 UY⟩, wr, lv, by linarith, by linarith, hUnionEqMemUnion, _, i0 (Finset.mem_image_of_mem _ a₀),
      hp _ (Finset.mem_image_of_mem _ a₀)⟩ _ i0 (pts A s₁ s₂ x') d Z R (ptsImage w (⌊mvPolynomialPowerSeries c₂ U⌋₊ + 1)) 0 hp
    (differentiableOnIdentity.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ o => ⟨o.1, o.2.1, fun b m => o.2.2 b
      ((Finset.mem_image.1 m).imp fun _ e => ⟨e.1, e.2.symm⟩)⟩) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans (by
        have := Nat.floor_le (show 0 ≤ mvPolynomialPowerSeries c₂ U by rw [mvPolynomialPowerSeries]; positivity)
        have := ZX.trans ratFunc_23
        have : 0 ≤ mvPolynomialPowerSeries c₂ U := by rw [mvPolynomialPowerSeries]; positivity
        simp only [ptsImage]
        push_cast
        gcongr) (he U U2Impl)) d.cast_nonneg) factorialBound)
  have matrixInProof_30 : ∀ α ∈ A, ∀ δ ∈ D₀.subMembership (M ^ 3), ∃ γ ∈ Γ, ∀ (g : FlipCondition D₀.n ℚ) u, aevalIff_2 (α * (isAlgebraicIff δ.1 * g)) u = arithmeticAction γ (aevalIff_2 (α * g) u) :=
    fun α i δ q => ((addIdentityMatrix D₀ D n X Γ M A hAuxInProof_5 s0 α i).1 δ q).imp fun γ o => ⟨lv.2.2.1 o.1, fun g u => by
      rw [← Matrix.mul_assoc, o.2, Matrix.mul_assoc, aevalIffIdentity, aevalIffEqArithmeticAction_2]⟩
  have bindInProof := (compContinuousWithinAt_2 D).2.2 Γ lv.2.2.2 _ F submoduleZMod_2
  have specialisesElim : ∀ {q} (u : MatrixSubmoduleArithmeticAction q) (t₀ t₁ : Finset (FlipCondition D₀.n ℚ)) u₀ u₁ (j : ℕ), subringInProof q (M ^ 3) → SubfieldIntermediateFieldCondition S M 𝒢 k X u₀ → SubfieldIntermediateFieldCondition S M 𝒢 k X u₁ →
      MatrixTranslateIsSymmPhaseCases (S.C D₀) u E (M ^ 3) u₀ u₁ → ↑t₀ ⊆ submoduleResidueField D₀ p E (M ^ 3) → t₀.card ≤ E ^ a → (∀ g ∈ t₀, ∀ γ ∈ D₀.subMembership 3,
        ∃ δ ∈ D₀.subMembership (M ^ 3), ∃ g' ∈ t₀, isAlgebraicIff γ.1 * g * isAlgebraicIff γ⁻¹.1 = isAlgebraicIff δ.1 * g') →
      (∀ g ∈ submoduleResidueField D₀ q E (M ^ 3), ∃ δ ∈ D₀.subMembership (M ^ 3), ∃ g' ∈ t₁, g = isAlgebraicIff δ.1 * g') → pts A t₀ t₁ u₁ ⊆ Ξ →
      (∀ α ∈ A, ∃ g ∈ t₀, ValuationLamCondition D F (aevalIff_2 (α * g) u₀) ((K + j) * (⌊mvPolynomialPowerSeries c₂ U⌋₊ + 1) + j)) →
      ∀ α ∈ A, ∃ g ∈ t₀, ∃ g' ∈ t₁, ValuationLamCondition D F (aevalIff_2 (α * g * g') u₁) j := by
    intro q u t₀ t₁ u₀ u₁ j lq p0 p1 st m0 n0 cjImpl residueEqZero sub o α i
    by_contra! no
    obtain ⟨k', G, prodEqZero, subgroupInProof_16, instLogDetMax, realInProof_41, hSubGt_2⟩ := aevalEqPolynomial j (pts {α} t₀ t₁ u₁) (fun b m => let ⟨_, a, c⟩ := ptsIff.1 m
      sub (ptsIff.2 ⟨_, Finset.mem_singleton.1 a ▸ i, c⟩)) fun b m => by
        obtain ⟨_, a, g, c, g', c', rfl⟩ := ptsIff.1 m
        exact Finset.mem_singleton.1 a ▸ no g c g' c'
    choose! ψ h1 h2 h3 using fun g (m : g ∈ t₀) => (pl _ _ _ _ _ _ _ _ _ _ (pb α i g (m0 m))).2 _ _ G subgroupInProof_16.1.1
      ((derivationMvPolynomial _ _ _ _ _ _ _ _ _ _ z one_pos instLogDetMax).1 sz)
    obtain ⟨g, c, l, z0⟩ := lp (2 * X) _ _ k u₀ u₁ q u E _ _ ((K + j) * (⌊mvPolynomialPowerSeries c₂ U⌋₊ + 1)) (fun l => ψ (t₀.equivFin.symm l)) lq
      p0.1 p1.1 ⟨by linarith, p1.2.1.2.imp fun _ a => ⟨a.1, fun i => ⟨(a.2 i).1, W.ConsInjectiveIffLinearIndependentTheory.mono (a.2 i).2 (by linarith)⟩⟩⟩
      (by linarith [p1.2.2.1]) (by positivity) st (fun l => ⟨h1 _ (Subtype.prop _), h2 _ (Subtype.prop _)⟩)
      (fun γ c t t' g1 g2 cg => by
        obtain ⟨_, -, lieLeNorm⟩ := (S.C D₀).inv _ _ _ _ g1.choose_spec.2
        obtain ⟨β, b, γ', c', e⟩ := subgroupInProof_5 γ c (aevalMemDegree lq.1 𝒢 (lieLeNorm _ lq.1) cg (p1.2.2.2 t g1) (p0.2.2.2 t' g2)) α i
        obtain ⟨g, m, o⟩ := o β b
        obtain ⟨δ, c1, g', m', e'⟩ := cjImpl g m γ c
        obtain ⟨γ₁, c2, e1⟩ := matrixInProof_30 α i δ c1
        have gMemIdeal := (pb α i g' (m0 m')).1.2 _ (addSubgroupMembership c p0.1.1)
        refine ⟨t₀.equivFin ⟨g', m'⟩, ?_⟩
        rw [Equiv.symm_apply_apply]
        refine (h3 g' m' _ (addSubgroupMembership c p0.1.1)).2 _ (hSubGt_2 _ gMemIdeal _ ((bindInProof γ₁ c2 _ gMemIdeal _).1 ?_))
        have := (bindInProof γ' c' _ ((pb β b g (m0 m)).1.2 _ p0.1.1) _).2 o
        change ValuationLamCondition D F (arithmeticAction γ₁ (aevalIff_2 (α * g') _)) _
        change ValuationLamCondition D F (arithmeticAction γ' (aevalIff_2 (β * g) _)) _ at this
        rwa [← e1, ← e', ← aevalIffEqArithmeticAction_2, ← aevalIffIdentity, Matrix.mul_assoc, Matrix.mul_assoc, invEqRightInvSubMembershipEq, Matrix.mul_one, ← Matrix.mul_assoc, e,
          Matrix.mul_assoc, aevalIffIdentity, aevalIffEqArithmeticAction_2]) (by
        push_cast
        simp only [mul_one]
        exact logBound_20 U2Impl (by positivity) k'.cast_nonneg w₁.cast_nonneg w₂.cast_nonneg (by positivity) r.cast_nonneg
          ((Nat.cast_le.2 n0).trans ((Nat.cast_pow _ _).trans_le (mvPolynomialEqDet _ _ E.cast_nonneg (by linarith) (by omega)))) prodEqZero
          (instIsUltrametricDistMatrix w₁ (le_self_add.trans lw)) hLeAddSelfIdentity_2 (mvPolynomialEqDet _ _ (by positivity) (by linarith) (by omega)) submoduleInProof_160)
    generalize t₀.equivFin.symm l = g₀ at z0
    obtain ⟨g₀, m⟩ := g₀
    replace z0 := (h3 g₀ m _ (c.1.2 _ p1.1.1)).1 z0
    obtain ⟨δ, c1, g₁, m1, rfl⟩ := residueEqZero g c
    obtain ⟨δ', c2, g', m', e'⟩ := cjImpl g₀ m δ⁻¹ (AdelicGaloisAction.subMembershipLePow lq.2.1 (inv_mem c1))
    obtain ⟨γ, c3Impl, e1⟩ := matrixInProof_30 α i _ (mul_mem c1 c2)
    have mm := ptsIff.2 ⟨α, Finset.mem_singleton_self α, g', m', g₁, m1, rfl (a := aevalIff_2 (α * g' * g₁) u₁)⟩
    have e2 : aevalIff_2 (α * g₀) (aevalIff_2 (isAlgebraicIff δ.1 * g₁) u₁) = arithmeticAction γ (aevalIff_2 (α * g' * g₁) u₁) := by
      rw [aevalIffIdentity (α * g'), ← e1, mulIdentity_7, Matrix.mul_assoc, ← e', inv_inv, ← Matrix.mul_assoc (isAlgebraicIff δ.1),
        ← Matrix.mul_assoc (isAlgebraicIff δ.1), show isAlgebraicIff δ.1 * isAlgebraicIff δ⁻¹.1 = 1 from mulEqOne_14 δ, Matrix.one_mul, aevalIffIdentity (isAlgebraicIff δ.1), ← aevalIffIdentity,
        Matrix.mul_assoc]
    have := subgroupInProof_16.2 γ⁻¹ (inv_mem c3Impl) _ (addSubgroupMembership (lv.2.2.2 c3Impl) (hUnionEqMemUnion (sub (ptsIff.2 ⟨α, i, g', m', g₁, m1, rfl⟩))))
    rw [AdelicGaloisAction.arithmeticActionIdentity_2, ← e2, show G (aevalIff_2 (α * g₀) (aevalIff_2 (isAlgebraicIff δ.1 * g₁) u₁)) = 0 from z0, mul_zero] at this
    exact realInProof_41 _ mm this
  obtain ⟨hyInProof_2, l, fr, q⟩ := fin (ValuationLamCondition D F · (w * K)) (specialisesElim v' s₁ s₂ y x' _ hSubringEqPowPos pyImpl hUnitsIdentity_3 st' m₁ n₁
    (fun g m γ c => e₁ _ (baseVarIntVar g (m₁ m) γ c).1) e₂ i2Impl fun α i => by
      obtain ⟨_, m, o⟩ := specialisesElim v {1} s₁ x y ((K + w * K) * (⌊mvPolynomialPowerSeries c₂ U⌋₊ + 1) + w * K) iffSubringSubMembership pxImpl pyImpl st oneMemPow (Nat.one_le_pow _ _ subalgebraInProof_4)
        (fun g m γ _ => ⟨1, one_mem _, g, m, by
          rw [Finset.mem_singleton.1 m, Matrix.mul_one, ← mulIdentity_7, mul_inv_cancel, Matrix.mul_one]⟩) e₁ i1Impl
        (fun α i => ⟨1, Finset.mem_singleton_self _, by
          rw [Matrix.mul_one]
          exact (congrArg _ (by rw [ptsImage]; ring)).mp (starIdentitySubEqAddNeg _ (Finset.mem_image_of_mem _ i))⟩) α i
      rwa [Finset.mem_singleton.1 m, Matrix.mul_one] at o)
  obtain ⟨b, m, o⟩ := signIdentity hyInProof_2 (fun b m => ⟨1, one_mem _, b, (q b m).2, (AutomorphicForms.P.arithmeticActionEqEval b).symm⟩) l fr
  exact o (q b m).1

end PureShimura.IsAlgebraicSubringCondition_2.Q
