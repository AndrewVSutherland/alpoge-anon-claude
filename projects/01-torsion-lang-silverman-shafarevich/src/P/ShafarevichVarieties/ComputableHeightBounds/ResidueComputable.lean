import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.AlternantForms.LeAddSelfIsWeightedHomogeneous
import P.ShafarevichVarieties.ComputableHeightBounds.FderivEqAdd
import P.ShafarevichVarieties.ComputableHeightBounds.MemRangeSuccIffCastMul
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl
open Fintype (card)
namespace ProjectiveVarieties.E
namespace CharZeroIsAlgClosedCondition_2
open MapMonomialFinrankOfPiTheory (idealInProof mvPolynomialPolynomial_3 fderivEqAdd)
attribute [local irreducible] elimInr_3
variable {s N d e : ℕ} (c : ℕ) (ζ : Fin e → elimInr s N → Fin (d + 1))
def disjointCen (d : ℕ) : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N) → ℕ := Sum.elim (fun _ => d) fun _ => c * (d - 1)
section
variable {A B : Type} [CommRing A] [CommRing B] (F : LieSubmoduleSubmoduleCondition_2 s N A)
def matrixEqOne_4 : Matrix (Fin N × Fin N) (Fin e) A := .of fun r t => eval (fun q => ((ζ t q : ℕ) : A)) (fderivEqAdd F r)
def mvPowerSeriesDvdDiagonal := mvPolynomialPolynomial_3 c fun t => idealInProof F fun q => ((ζ t q : ℕ) : A)
theorem algebraMapIdentity_18 (ψ : A →+* B) : matrixEqOne_4 ζ (map ψ F) = (matrixEqOne_4 ζ F).map ψ ∧ ∀ n, matrixInProof_125 (mvPowerSeriesDvdDiagonal c ζ (map ψ F)) n e = (matrixInProof_125 (mvPowerSeriesDvdDiagonal c ζ F) n e).map ψ := by
  have z : ∀ t, (ψ ∘ fun q => ((ζ t q : ℕ) : A)) = fun q => ((ζ t q : ℕ) : B) := fun t => funext fun q => map_natCast ψ _
  refine ⟨Matrix.ext fun r t => ?_, fun n => Matrix.ext fun α p => ?_⟩
  · rw [Matrix.map_apply, matrixEqOne_4, matrixEqOne_4, Matrix.of_apply, Matrix.of_apply, ← MapMonomialFinrankOfPiTheory.evalIdentity_186, z]
  · simp only [Matrix.map_apply, matrixInProof_125, Matrix.of_apply, mvPowerSeriesDvdDiagonal, ← coeff_map, map_mul, map_monomial, map_one, MapMonomialFinrankOfPiTheory.singleIdentity_18, MapMonomialFinrankOfPiTheory.idealIdentity_43, z]
variable {F}
theorem hom (o : CramerGeneratesSolutionsGlobalData) (h : SupportElimInrCondition d F) (j) : (mvPowerSeriesDvdDiagonal c ζ F j).IsHomogeneous (disjointCen c d j) := by
  have a : ∀ z, (idealInProof F z).IsHomogeneous d := fun z => (mem_homogeneousSubmodule d _).1 (Submodule.span_le.2 (Set.range_subset_iff.2 fun β =>
    (mem_homogeneousSubmodule d _).2 (((o.valueEqZero_11 s N d).2 A F h).1 β)) (MapMonomialFinrankOfPiTheory.idealMemSubmodule h z))
  obtain j | j := j
  · rw [mvPowerSeriesDvdDiagonal, mvPolynomialPolynomial_3, disjointCen, Sum.elim_inl, Sum.elim_inl]
    exact a _
  · rw [mvPowerSeriesDvdDiagonal, mvPolynomialPolynomial_3, disjointCen, Sum.elim_inr, Sum.elim_inr]
    exact (o.gen N A _ _).2.2.1 d c (fun _ => a _) _ _
end
section
variable {k : Type} [Field k] {F : LieSubmoduleSubmoduleCondition_2 s N k} (grImpl : TendstoFinsetSumCondition) (injectiveIdentity : ζ.Surjective) (pairIdentity : (d.factorial : k) ≠ 0) (h : SupportElimInrCondition d F)
include grImpl injectiveIdentity pairIdentity h
theorem yEqZero_4 {I : _} (n : (matrixInProof_85 I F).det ≠ 0) (y : Fin N × Fin N → k) (z : ∀ t, ∑ r, matrixEqOne_4 ζ F r t * y r = 0) : y = 0 := by
  have e : instMulActionInProof (.of fun i j => y (i, j)) F = ∑ r : Fin N × Fin N, C (y r) * fderivEqAdd F r := by
    simp only [instMulActionInProof, fderivEqAdd, Finset.mul_sum, ← Fintype.sum_prod_type', Matrix.of_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  have q := (grImpl s N d k _ pairIdentity (valueEqZero_17 h (.of fun i j => y (i, j)))).1 (injectiveIdentity.forall.2 fun t => by
    simp only [e, map_sum, map_mul, eval_C, mul_comm (y _)]
    exact z t)
  exact Matrix.eq_zero_of_mulVec_eq_zero n (funext fun r => (B2Impl.co (.of fun i j => y (i, j)) F I r).symm.trans (by rw [q]; rfl))
theorem notSubringGen (r : ComplexCarrier c (valueEqZero_11 d F)) (K : Type) [Field K] (φ : k →+* K) (x : Fin N → K) : ¬ subringInProof_3 (gen (mvPowerSeriesDvdDiagonal c ζ F)) φ x := fun o => by
  have a : ∀ β, valueEqZero_11 d F β ∈ Submodule.span k (Set.range fun t => idealInProof F fun q => ((ζ t q : ℕ) : k)) := fun β =>
    Submodule.span_mono (Set.range_subset_iff.2 (injectiveIdentity.forall.2 fun t => Set.mem_range.2 ⟨t, by rw [evalEqUniv, idealInProof]⟩)) ((grImpl s N d k F pairIdentity h).2 β)
  choose w hw using fun β => (Submodule.mem_span_range_iff_exists_fun k).1 (a β)
  have m : ∀ j, mvPowerSeriesDvdDiagonal c ζ F j ∈ gen (mvPowerSeriesDvdDiagonal c ζ F) := fun j => Ideal.subset_span ⟨j, rfl⟩
  obtain ⟨ι, κ, n⟩ := r K φ x ⟨o.1, fun f hf => o.2 f ((Ideal.span_le.2 (Set.range_subset_iff.2 fun β => hw β ▸
    sum_mem fun t _ => Submodule.smul_of_tower_mem _ _ (m (.inl t))) : _ ≤ gen (mvPowerSeriesDvdDiagonal c ζ F)) hf)⟩
  have := MapMonomialFinrankOfPiTheory.univMembership (gen (mvPowerSeriesDvdDiagonal c ζ F)) (fun a t => C (w (ι a) t)) (fun t b => pderiv (κ b) (idealInProof F fun q => ((ζ t q : ℕ) : k))) fun ι => m (.inr (ι, κ))
  simp only [C_mul', ← Derivation.map_smul, ← map_sum, hw] at this
  exact n (o.2 _ this)
end
theorem zMembership_2 {K : Type} [Field K] {F : LieSubmoduleSubmoduleCondition_2 s N K} {b u : ℕ} {T : ℝ} (t : 2 ≤ T) (h : matrixInProof_7 b T u F) (u1 : 1 ≤ u) (a1 : card (elimInr s N) ≤ u) (a2 : c ≤ u) (a3 : c.factorial ≤ u)
    (a4Impl : d ≤ u) (ackBound_2 : s + 1 ≤ u) (ackBound_3 : e ≤ u) : (∀ r j, subringInProof_5 b T (24 * u ^ 4) (matrixEqOne_4 ζ F r j)) ∧ ∀ α p, subringInProof_5 b T (24 * u ^ 4) (matrixInProof_125 (mvPowerSeriesDvdDiagonal c ζ F) (fun j => e - disjointCen c d j) e α p) := by
  obtain ⟨p1, p2, p3Impl, primrecGtPair⟩ := finiteDimensionalNeIsIntegral u1 a1 a2 a3
  have z : ∀ j q, subringInProof_5 b T u ((ζ j q : ℕ) : K) := fun j q => subringInProof_5.contDiffAtEqFderiv_2 t ((ζ j q).is_le.trans a4Impl)
  have l := fun j => h.intermediateFieldGt t (m := u) (G := fun q => if q.1 = 0 then X q.2 else C ((ζ j q : ℕ) : K)) fun q => by
    split_ifs
    exacts [matrixInProof_7.X t _ u1, matrixInProof_7.optionEquivLeftEqZero (α := 0) (fun _ => Nat.zero_le _) (z j q)]
  have l' : ∀ j, matrixInProof_7 b T (11 * u ^ 4) (mvPowerSeriesDvdDiagonal c ζ F j) := Sum.forall.2 ⟨fun j => (l j).up t p2, fun j => (matrixInProof_7.det t fun i m => (l (j.1 i)).aevalEqPolynomial t (j.2 m)).up t p3Impl⟩
  exact ⟨fun r j => ((matrixInProof_7.mprInProof t (m := u) (((Fintype.card_fin _).trans_le ackBound_2).trans Nat.lt_two_pow_self.le) fun i => (matrixInProof_7.X t _ u1).mul (h.aevalEqPolynomial t _)).ev t (z j)).up t primrecGtPair,
    fun α p => (((matrixInProof_7.optionEquivLeftEqZero (k := u) (fun v => (kBound_8 p.2 v).trans ((Nat.sub_le _ _).trans ackBound_3)) (subringInProof_5.ackMembership t)).mul (l' p.1)).prodGt t _).up t (by omega)⟩
theorem renameEqCoeff (k : PrimrecFactorialCondition) {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : ∃ c, Computable c ∧ ∀ σ, ∃ e u p m, e = f (σ * σ + σ) + (σ + 1) ^ (σ * σ + σ) + (σ * σ + σ) ∧
    u = e + σ.factorial ∧ p = (e + 1) ^ σ ∧ m = e + e + p + (e + p * p) * p ∧ c σ = g m * (1 + 1) + (0 + (u * (24 * u ^ 4) + 1)) + 1 + (e + e + 1 + m * m + m * m) := by
  have add := fun {f g} a b => ((k f g).2 a b).1
  have mul := fun {f g} a b => ((k f g).2 a b).2.1
  have pow := fun {f g} a b => ((k f g).2 a b).2.2.1
  have i : Computable fun σ : ℕ => σ := Computable.id
  have n := @Computable.const ℕ ℕ _ _
  have a := add (mul i i) i
  have e := add (add (hf.comp a) (pow (add i (n 1)) a)) a
  have u := add e ((k _ _).2 i i).2.2.2
  have p := pow (add e (n 1)) i
  have m := add (add (add e e) p) (mul (add e (mul p p)) p)
  exact ⟨_, add (add (add (mul (hg.comp m) (n (1 + 1))) (add (n 0) (add (mul u (mul (n 24) (pow u (n 4)))) (n 1)))) (n 1))
    (add (add (add (add e e) (n 1)) (mul m m)) (mul m m)), fun σ => ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
end CharZeroIsAlgClosedCondition_2
open CharZeroIsAlgClosedCondition_2 in
theorem elimIdentityElimMap : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → IsHomogeneousSubringCondition → NumberFieldMatrixCondition_23 → TendstoFinsetSumCondition → CoeffFinrankCondition := by
  rintro o elimIdentity_3 ⟨f, hf, elimInProof_5⟩ ⟨g, hg, ssImpl⟩ grImpl
  obtain ⟨C₀, hC, k⟩ := renameEqCoeff elimIdentity_3.searchInProof hf hg
  refine ⟨C₀, hC, fun σ s N n d a b K _ _ F sz _ aMemIntermediateField M H M0 H1 sF go => ?_⟩
  obtain ⟨e, u, p, m, he, hu, hp, hm, hc⟩ := k σ
  have cN : N - (n + 1) ≤ σ := by omega
  generalize N - (n + 1) = c at go cN ⊢
  generalize C₀ σ = C' at hc ⊢
  have v1 : card (elimInr s N) ≤ σ * σ + σ := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← add_one_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  have v2 : (d + 1) ^ card (elimInr s N) ≤ (σ + 1) ^ (σ * σ + σ) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) v1)
  have v3 : 0 < (σ + 1) ^ (σ * σ + σ) := by positivity
  have gLePow : c.factorial ≤ σ.factorial := Nat.factorial_le cN
  have isDedekindDomainHeightOneSpectrum : ∀ j : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N), disjointCen c d j ≤ σ * σ + σ := Sum.forall.2 ⟨fun _ => (by omega : d ≤ _),
    fun _ => (Nat.mul_le_mul cN (by omega : d - 1 ≤ σ)).trans le_self_add⟩
  have v6 : ∀ x ≤ e + 1, ∀ y ≤ σ, x ^ y ≤ p := fun x a y b => hp ▸ (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  have hCardEqCardFin : ∀ x ≤ e, card (subringInProof_17 N x) ≤ p := fun x a => (isTranscendenceBasisEqTrdeg _ fun α h => kBound_8 ⟨α, h⟩).trans (v6 _ (by omega) _ (by rw [Fintype.card_fin]; omega))
  have hAlgebraMapIdentity_21 : ∀ α ∈ F.support, ∀ v, α v ≤ d := fun α h v =>
    (Finset.single_le_sum (f := fun i => α (v.1, i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v.2)).trans_eq (B2Impl.sumIff_7.1 (aMemIntermediateField.valueEqZero_17 h) v.1)
  have hResidue := (isTranscendenceBasisEqTrdeg _ hAlgebraMapIdentity_21).trans v2
  have w1Impl : card (Fin N × Fin N) + card (Fin e) ≤ m := by
    have : N * N ≤ σ * σ := Nat.mul_le_mul (by omega) (by omega)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  have w2Impl : card (subringInProof_17 N e) + card (Σ j : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N), subringInProof_17 N (e - disjointCen c d j)) ≤ m := by
    rw [Fintype.card_sigma, hm]
    refine add_le_add ((hCardEqCardFin e le_rfl).trans le_add_self) ((Finset.sum_le_card_nsmul _ _ _ fun j _ => hCardEqCardFin _ (Nat.sub_le _ _)).trans (Nat.mul_le_mul_right p ?_))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact add_le_add le_rfl (Nat.mul_le_mul (v6 _ (by omega) _ cN) (v6 _ (by omega) _ cN))
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (α := elimInr s N → Fin (d + 1)) (β := Fin e) (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; omega)
  obtain ⟨ζ, injectiveIdentity⟩ : ∃ ζ : Fin e → elimInr s N → Fin (d + 1), ζ.Surjective := ⟨_, Function.invFun_surjective ε.injective⟩
  obtain ⟨t, β, b0Impl, traceEnd, ex⟩ := algebraMapIdentity (u := u) H1 (by omega) (by omega) (fun α h v => (hAlgebraMapIdentity_21 α h v).trans (by omega)) sF
  obtain ⟨s1, s2⟩ := zMembership_2 c ζ t ex (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have un : ∀ O : ValuationSubring K, O.valuation ((M * d.factorial : ℕ) : K) = 1 → O.valuation (M : K) = 1 ∧ (d.factorial : IsLocalRing.ResidueField O) ≠ 0 := fun O h => by
    have q : IsUnit ((M : O) * (d.factorial : O)) := (O.valuation_eq_one_iff _).2 (by simpa using h)
    exact ⟨by simpa using (O.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_left q), by simpa using ((isUnit_of_mul_isUnit_right q).map (IsLocalRing.residue O)).ne_zero⟩
  have mu : ∀ (O : ValuationSubring K) (F₀ : LieSubmoduleSubmoduleCondition_2 s N O), map O.subtype F₀ = F → SupportElimInrCondition d (map (IsLocalRing.residue O) F₀) := fun O F₀ q =>
    (support_map_subset _ _).trans ((support_map_of_injective F₀ O.subtype_injective).ge.trans (q ▸ aMemIntermediateField.valueEqZero_17 :))
  have T1 : 1 ≤ ((2 * H) ^ u) ^ (24 * u ^ 4) := one_le_pow₀ (by linarith)
  have M1Impl := Nat.mul_pos M0 d.factorial_pos
  obtain ⟨B₁, e1, r1⟩ := ssImpl m _ _ K (matrixEqOne_4 ζ F) _ _ w1Impl M1Impl T1 (fun i j => (s1 i j).size b0Impl traceEnd) fun O h => by
    obtain ⟨F₀, q, -, I, n⟩ := go O (un O h).1
    rw [← q, (algebraMapIdentity_18 c ζ F₀ _).1]
    refine existsMvPolynomialAeval O _ ?_
    rw [← (algebraMapIdentity_18 c ζ F₀ _).1]
    refine yEqZero_4 ζ grImpl injectiveIdentity (un O h).2 (mu O F₀ q) (I := I) ?_
    rw [((o.aevalInProof s N O F₀).2.2.2.2.2.1 _ _).2.2.1]
    exact (RingHom.map_det _ _).symm.trans_ne (n.map (IsLocalRing.residue O)).ne_zero
  obtain ⟨B₂, e2, r2⟩ := ssImpl m _ _ K (matrixInProof_125 (mvPowerSeriesDvdDiagonal c ζ F) (fun j => e - disjointCen c d j) e) _ _ w2Impl M1Impl T1 (fun i j => (s2 i j).size b0Impl traceEnd) fun O h => by
    obtain ⟨F₀, q, rk, -⟩ := go O (un O h).1
    rw [← q, (algebraMapIdentity_18 c ζ F₀ _).2]
    refine existsMvPolynomialAeval O _ ?_
    rw [← (algebraMapIdentity_18 c ζ F₀ _).2]
    have hm := hom c ζ o (mu O F₀ q)
    obtain ⟨⟨τ, -, hτ⟩, -⟩ := o.valueEqZero_11 s N d
    replace rk := (((o.gen N O _ _).2.2.2 _ (IsLocalRing.residue O)).2.2.1 c).1 rk
    rw [show toAffinePoint (IsLocalRing.residue O) (valueEqZero_11 d F₀) = valueEqZero_11 d (map (IsLocalRing.residue O) F₀) from funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [toAffinePoint, hτ, coeff_map, coeff_map, hτ]] at rk
    exact yEqZero_3 _ _ fun α => (((o.gen N _ _ _).2.1 _ hm).2.2 _ (elimInProof_5 _ N (by omega) _ _ _ _ (fun j => ⟨hm j, isDedekindDomainHeightOneSpectrum j⟩) (notSubringGen c ζ grImpl injectiveIdentity (un O h).2 (mu O F₀ q) rk) e (by omega) _
      (isHomogeneous_monomial _ (finsuppAntidiagIffDegree.1 α.2))) e (isHomogeneous_monomial _ (finsuppAntidiagIffDegree.1 α.2))).imp fun _ x => ⟨fun j => (x.1 j).1, x.2⟩
  obtain ⟨y, y1Impl, y2⟩ := mvPolynomialEqRange (c := C') (Sum.elim (Sum.elim (fun α : F.support => F.coeff α) fun i : Fin (d + 1) => ((i : ℕ) : K))
    (Sum.elim (Function.uncurry B₁) (Function.uncurry B₂))) (by
      have x1 := Nat.mul_le_mul (le_add_self.trans w1Impl) (le_self_add.trans w1Impl)
      have x2Impl := Nat.mul_le_mul (le_add_self.trans w2Impl) (le_self_add.trans w2Impl)
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod (Sigma _), Fintype.card_fin (d + 1)]
      omega)
  refine ⟨e, by omega, y, ⟨fun α => or_iff_not_imp_left.2 fun q => y1Impl (.inl (.inl ⟨α, mem_support_iff.2 q⟩)), fun t q => ((ζ t q : ℕ) : K), fun r t => B₁ t r,
    fun t => ⟨fun q => .inr (y1Impl (.inl (.inr (ζ t q)))), fun r => .inr (y1Impl (.inr (.inl (t, r))))⟩, MapMonomialFinrankOfPiTheory.matrixIffEval.2 fun r r' => ?_, fun l => ⟨_, fun j => ⟨(subringMonomial _).totalDegree_le.trans
      (Nat.sub_le _ _), fun γ => (idealEqFinrank _ γ).imp_right fun ⟨β, q⟩ => q ▸ y1Impl (.inr (.inr (⟨j, β⟩, _)))⟩, X_pow_eq_monomial.trans (bindEqAdd _ _ (fun j => ⟨hom c ζ o aMemIntermediateField.valueEqZero_17 j,
        Nat.sub_add_cancel ((isDedekindDomainHeightOneSpectrum j).trans (by omega))⟩) e2 ⟨.single l e, finsuppAntidiagIffDegree.2 (Finsupp.degree_single _ _)⟩)⟩⟩, fun i => ?_⟩
  · simpa only [Matrix.mul_apply, Matrix.one_apply, matrixEqOne_4, Matrix.of_apply, mul_comm, eq_comm] using congrFun (congrFun e1 r') r
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  generalize |(discr K : ℝ)| = D at r1 r2 D1 ⊢
  have submonoidInProof := one_le_mul_of_one_le_of_one_le H1 D1
  have G2 := one_le_mul_of_one_le_of_one_le T1 D1
  have MvPolynomialIdealCondition := le_mul_of_one_le_right (zero_le_one.trans H1) D1
  have subgroupInProof_6 := le_mul_of_one_le_left (zero_le_one.trans D1) H1
  have R : 1 ≤ finrank ℚ K := finrank_pos
  have l1 : ((2 * H) ^ u) ^ (24 * u ^ 4) * D ≤ valuationLePow (0 + (u * (24 * u ^ 4) + 1)) (finrank ℚ K) (H * D) := by
    refine le_trans ?_ (elimIdentity_3.searchInProof_2 0 0 _ 0 _ _ 0 R submonoidInProof).2.2.2.2.1
    rw [valuationLePow, pow_zero, pow_one, ← pow_mul, pow_succ (2 * (H * D))]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _) (by linarith) (by linarith) (by positivity)
  have l2Impl := (((elimIdentity_3.searchInProof_2 (g m) _ _ _ 0 _ _ R G2).2.2.1 le_rfl le_rfl l1).trans ((elimIdentity_3.searchInProof_2 (g m) _ _ _ 1 _ 0 R submonoidInProof).2.2.2.2.2.2.1 (one_mul _).ge).1).trans
    ((elimIdentity_3.searchInProof_2 _ C' _ _ 0 _ _ R submonoidInProof).2.2.1 (by omega) le_rfl le_rfl)
  have expLeNorm := ((le_mul_of_one_le_right (zero_le_one.trans T1) D1).trans (elimIdentity_3.searchInProof_2 (g m) 0 _ 0 0 _ 0 R G2).1).trans l2Impl
  have logLeMul := (finiteDimensionalNeIsIntegral (u := u) (by omega) le_rfl le_rfl le_rfl).1
  have oneLtValuation : ∀ j ≤ d, CardNatAbsCondition (valuationLePow C' (finrank ℚ K) (H * D)) (j : K) ∧ subalgebraMvPolynomial (M * d.factorial) fun O : ValuationSubring K => (j : K) ∈ O := fun j h =>
    ⟨T2Impl.mono ((subringInProof_5.contDiffAtEqFderiv_2 t (by omega)).size b0Impl traceEnd) expLeNorm, fun O _ => natCast_mem O j⟩
  obtain q | ⟨(α | j) | x | x, q⟩ := y2 i
  · rw [q, ← Nat.cast_zero]
    exact oneLtValuation 0 d.zero_le
  all_goals rw [← q]
  · exact ⟨T2Impl.mono (sF α) (MvPolynomialIdealCondition.trans (elimIdentity_3.searchInProof_2 C' 0 _ 0 0 _ 0 R submonoidInProof).1), fun O h => (go O (un O h).1).elim fun F₀ x =>
      Set.mem_of_eq_of_mem ((congrArg (·.coeff α.1) x.1).symm.trans (coeff_map _ _ _)) (F₀.coeff α.1).2⟩
  · exact oneLtValuation j j.is_le
  · exact ⟨T2Impl.mono (r1 _ _).1 l2Impl, (r1 _ _).2⟩
  · exact ⟨T2Impl.mono (r2 _ _).1 l2Impl, (r2 _ _).2⟩
end ProjectiveVarieties.E
