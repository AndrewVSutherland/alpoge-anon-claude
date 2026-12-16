import P.TranscendenceValuations.TaylorEmbeddings.ArtinLSeries
import P.TranscendenceValuations.TaylorEmbeddings.OfVectorSpaceAlgebraicIndependentIffInjectiveAeval

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ForallMemRangeFinParamTheory
open Set TensorProduct IntermediateField Cardinal MvPowerSeries
section detIdentity_2
variable {k F K L M N E A σ ι : Type} [Field k] [Field F] [Field K] [Field L] [Field M] [Field N] [Field E] [Field A]
theorem gramEqDet [Fintype ι] [Algebra F E] (j : E →+* M) (X : ι → M) (e : ι → E)
    (h : ∀ φ : E →ₗ[F] F, ∑ i, X i * j (algebraMap F E (φ (e i))) = 0) : ∑ i, X i * j (e i) = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace F E
  let s := Finset.univ.biUnion fun i => (b.repr (e i)).support
  have he : ∀ i, e i = ∑ l ∈ s, algebraMap F E (b.coord l (e i)) * b l := fun i => by
    refine (b.linearCombination_repr (e i)).symm.trans ?_
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun i => (b.repr (e i)).support) (Finset.mem_univ i)) (fun l (a : F) => a • b l) fun _ _ => zero_smul _ _]
    exact Finset.sum_congr rfl fun l _ => Algebra.smul_def _ _
  calc ∑ i, X i * j (e i) = ∑ i, ∑ l ∈ s, X i * j (algebraMap F E (b.coord l (e i))) * j (b l) := Finset.sum_congr rfl fun i _ => by
        refine (congrArg (fun a => X i * j a) (he i)).trans ?_
        simp only [map_sum, map_mul, Finset.mul_sum, mul_assoc]
    _ = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun l _ => by rw [← Finset.sum_mul, h, zero_mul]
theorem rootVojtaConjecture (A N M : Type) [Field A] [Field N] [Field M] [Algebra A N] [Algebra N M] [Algebra A M] [IsScalarTower A N M] : Algebra.trdeg A N + Algebra.trdeg N M = Algebra.trdeg A M := trdeg_add_eq A N
theorem logLeFinrank [Algebra A N] [Algebra N M] [Algebra A M] [IsScalarTower A N M] {v : ι → M} (hvImpl : AlgebraicIndependent A v) (ha : ∀ i, IsAlgebraic N (v i)) : #ι ≤ Algebra.trdeg A N := by
  let v' : ι → algebraicClosure N M := fun i => ⟨v i, mem_algebraicClosure_iff.2 (ha i)⟩
  have h1 : AlgebraicIndependent A v' := .of_comp ((algebraicClosure N M).val.restrictScalars A) hvImpl
  have h2 := rootVojtaConjecture A N (algebraicClosure N M)
  rw [trdeg_eq_zero (R := N), add_zero] at h2
  exact h1.cardinalMk_le_trdeg.trans_eq h2.symm
theorem adjoinEqTop [Algebra A L] [Finite σ] (S : Set L) (v : σ → L) (h : ∀ s ∈ S, IsAlgebraic (adjoin A (range v)) s) (hd : #σ ≤ Algebra.trdeg A (adjoin A S)) : AlgebraicIndependent A v := by
  obtain ⟨κ, w, hw⟩ := exists_isTranscendenceBasis' A (adjoin A S)
  have le : adjoin A S ≤ (algebraicClosure (adjoin A (range v)) L).restrictScalars A := adjoin_le_iff.2 fun s hs => mem_algebraicClosure_iff.2 (h s hs)
  have h1 := logLeFinrank (N := adjoin A (range v)) (hw.1.map' (f := (adjoin A S).val) Subtype.val_injective) fun i => mem_algebraicClosure_iff.1 (le (w i).2)
  let v' : σ → adjoin A (range v) := fun i => ⟨v i, subset_adjoin A _ ⟨i, rfl⟩⟩
  have top : adjoin A (range v') = ⊤ := IntermediateField.lift_injective (adjoin A (range v)) (by
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← range_comp]; rfl)
  have _i := StopLinTheory.aevalEqZero_6 (Algebra.adjoin A (range v')) top fun x hx => isAlgebraic_algebraMap (⟨x, Algebra.subset_adjoin hx⟩ : Algebra.adjoin A (range v'))
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite A v' ((hd.trans_eq hw.cardinalMk_eq_trdeg.symm).trans h1)).1.map' (f := (adjoin A (range v)).val) Subtype.val_injective
theorem finSuccEquivGtScalarColumnImage [CharZero F] [Finite σ] [Fintype ι] [Algebra F K] [Algebra A E] [Algebra E L] [Algebra A L] [IsScalarTower A E L] [Algebra.IsAlgebraic A E] [Algebra F E] [Algebra F L] [IsScalarTower F E L]
    (hg : NumberFieldHeightOneSpectrum F K) (j : K →ₐ[F] L) {z : σ → K} (hz : IsTranscendenceBasis F z) (hd : #σ ≤ Algebra.trdeg A (adjoin A (range j))) (g : ι → K) (e : ι → E)
    (h : ∑ i, j (g i) * algebraMap E L (e i) = 0) (φ : E →ₗ[F] F) : ∑ i, g i * algebraMap F K (φ (e i)) = 0 := by
  have le : ∀ a ∈ Algebra.adjoin F (range z), j a ∈ algebraicClosure (adjoin A (range (j ∘ z))) L := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨_, subset_adjoin A _ ⟨i, rfl⟩⟩ : adjoin A (range (j ∘ z))))
    | algebraMap c =>
      rw [j.commutes, IsScalarTower.algebraMap_apply F E L]
      exact mem_algebraicClosure_iff.2 (((Algebra.IsAlgebraic.isAlgebraic (R := A) (algebraMap F E c)).algebraMap (A := L)).tower_top _)
    | add _ _ _ _ p q => rw [map_add]; exact add_mem p q
    | mul _ _ _ _ p q => rw [map_mul]; exact mul_mem p q
  have algebraicIndependentElim : AlgebraicIndependent A (j ∘ z) := adjoinEqTop (range j) _ (forall_mem_range.2 fun a =>
    (IsAlgebraic.ringHom_of_comp_eq (S := algebraicClosure (adjoin A (range (j ∘ z))) L) ((j.toRingHom.comp (Algebra.adjoin F (range z)).val.toRingHom).codRestrict _ fun a => le a.1 a.2)
      j.toRingHom (hz.isAlgebraic.isAlgebraic a) (fun _ _ e => Subtype.ext (j.injective (congrArg Subtype.val e))) rfl).restrictScalars _) hd
  have h0 : (∑ i, e i ⊗ₜ[F] g i : E ⊗[F] K) = 0 := (injective_iff_map_eq_zero _).1 (StopLinTheory.injectiveInProof_62 hg j hz (algebraicIndependentElim.extendScalars E)) _ (by
    rw [map_sum, ← h]
    exact Finset.sum_congr rfl fun i _ => (StopLinTheory.algebraMapIdentity_44 j _ _).trans (mul_comm _ _))
  have h1 := congrArg (fun x => TensorProduct.lid F K (φ.rTensor K x)) h0
  simp only [map_sum, map_zero, LinearMap.rTensor_tmul, lid_tmul, Algebra.smul_def] at h1
  exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans h1
abbrev rtImpl [Algebra k K] [Algebra k L] (x x' : K →ₐ[k] L) : Cardinal := Algebra.trdeg x.fieldRange (adjoin x.fieldRange (range x'))
theorem topEqAlg [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K] [Algebra k A] [Algebra A E] [Algebra k E] [IsScalarTower k A E] [Algebra.IsAlgebraic A E] [Algebra F E] [IsScalarTower k F E]
    [Algebra k L] (ε : K ≃ₐ[k] A) {n d : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis k t) (hd : Algebra.trdeg F K = d) (x : K →ₐ[k] L) (f : F →ₐ[k] L)
    (H : ∀ (M : Type) [Field M] [Algebra k M] (j : E →ₐ[k] M) (i : L →ₐ[k] M) (y : K →ₐ[k] M), (∀ c, j (algebraMap F E c) = i (f c)) → (∀ a, y a = j (algebraMap A E (ε a))) → rtImpl y (i.comp x) ≤ d)
    (c : F) : IsAlgebraic x.fieldRange (f c) := by
  by_contra hc
  have matrixInProof_26 : Algebra.trdeg k K = n := ht.cardinalMk_eq_trdeg.symm.trans (mk_fin n)
  obtain ⟨κ, w, hw⟩ := exists_isTranscendenceBasis' F E
  have e1 := rootVojtaConjecture k A E
  rw [trdeg_eq_zero (R := A), add_zero, ← ε.trdeg_eq, matrixInProof_26] at e1
  have e2 := rootVojtaConjecture k F E
  have e3Impl := rootVojtaConjecture k F K
  rw [← e1, ← hw.cardinalMk_eq_trdeg] at e2
  rw [hd, matrixInProof_26] at e3Impl
  obtain ⟨p, hp⟩ := lt_aleph0.1 (((self_le_add_right _ _).trans_eq e2).trans_lt (natCast_lt_aleph0))
  obtain ⟨q, hq⟩ := lt_aleph0.1 (((self_le_add_left _ _).trans_eq e2).trans_lt (natCast_lt_aleph0))
  have _i : Finite κ := lt_aleph0_iff_finite.1 (hq ▸ natCast_lt_aleph0)
  rw [hp] at e2 e3Impl
  rw [hq] at e2
  let _i : Algebra F L := f.toRingHom.toAlgebra
  obtain ⟨M, _, _, _, _, j, top, tr⟩ := StopLinTheory.intermediateFieldEqTrdeg hw L
  let _i : Algebra k M := ((algebraMap L M).comp (algebraMap k L)).toAlgebra
  have _i : IsScalarTower k L M := .of_algebraMap_eq fun _ => rfl
  have _i : IsScalarTower k F M := .of_algebraMap_eq fun a => (congrArg (algebraMap L M) (f.commutes a).symm).trans (IsScalarTower.algebraMap_apply F L M _).symm
  have h1 : AlgebraicIndependent k (x ∘ t) := ht.1.map' x.injective
  have le : Algebra.adjoin k (range (x ∘ t)) ≤ x.fieldRange.toSubalgebra := Algebra.adjoin_le (range_subset_iff.2 fun i => ⟨t i, rfl⟩)
  have h2 := (h1.option_iff_transcendental (f c)).2 fun h => hc (IsAlgebraic.ringHom_of_comp_eq (S := x.fieldRange) (Subalgebra.inclusion le).toRingHom (RingHom.id L) h (Subalgebra.inclusion_injective le) rfl)
  have h3 := h2.sumElim_comp (StopLinTheory.evalBoundInProof_3 j hw top tr)
  let y : K →ₐ[k] M := (j.restrictScalars k).comp ((IsScalarTower.toAlgHom k A E).comp ε.toAlgHom)
  have castGt : ∀ c, j (algebraMap F E c) = algebraMap L M (f c) := fun c => (j.commutes c).trans (IsScalarTower.algebraMap_apply F L M c)
  have h4 := H M (j.restrictScalars k) (IsScalarTower.toAlgHom k L M) y castGt fun _ => rfl
  have h5 : ∀ e, IsAlgebraic (adjoin y.fieldRange (range ((IsScalarTower.toAlgHom k L M).comp x))) (j e) := fun e =>
    (IsAlgebraic.ringHom_of_comp_eq (S := y.fieldRange) ((j.toRingHom.comp (algebraMap A E)).codRestrict y.fieldRange fun a => AlgHom.mem_fieldRange.2 ⟨ε.symm a, congrArg (fun a => j (algebraMap A E a)) (ε.apply_symm_apply a)⟩)
      j.toRingHom (Algebra.IsAlgebraic.isAlgebraic (R := A) e) (RingHom.injective _) rfl).tower_top _
  have _i : IsScalarTower k (adjoin y.fieldRange (range ((IsScalarTower.toAlgHom k L M).comp x))) M := .of_algebraMap_eq fun _ => rfl
  have h6Impl := logLeFinrank (N := adjoin y.fieldRange (range ((IsScalarTower.toAlgHom k L M).comp x))) h3 (by
    rintro (i | _ | i)
    · exact h5 _
    · exact (congrArg (IsAlgebraic _) (castGt c)).mp (h5 _)
    · exact isAlgebraic_algebraMap (⟨_, subset_adjoin _ _ ⟨t i, rfl⟩⟩ : adjoin y.fieldRange (range ((IsScalarTower.toAlgHom k L M).comp x))))
  rw [← rootVojtaConjecture k y.fieldRange, ← y.equivFieldRange.trdeg_eq, matrixInProof_26, mk_sum, lift_id, lift_id, hq, mk_option, mk_fin] at h6Impl
  have h7 := h6Impl.trans (add_le_add le_rfl h4)
  norm_cast at h7 e2 e3Impl
  omega
theorem logPos_2 (P : ℕ → Cardinal.{0} → Prop) (n : ℕ) (h0 : ∃ c, P 0 c) (hb : ∀ i ≤ n, ∀ c, P i c → c < n) : ∃ (i d : ℕ), d < n ∧ P i d ∧ ∀ c, P (i + 1) c → c ≤ d := by
  by_contra h
  have : ∀ i ≤ n, ∃ c, P i c ∧ (i : Cardinal) ≤ c := fun i => by
    induction i with
    | zero => exact fun _ => h0.imp fun c hc => ⟨hc, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨c, p, l⟩ := ih (by omega)
      have l' := hb i (by omega) c p
      obtain ⟨d, rfl⟩ := lt_aleph0.1 (l'.trans natCast_lt_aleph0)
      by_contra h'
      refine h ⟨i, d, by exact_mod_cast l', p, fun c pc => ?_⟩
      obtain ⟨d', rfl⟩ := lt_aleph0.1 ((hb _ hi c pc).trans natCast_lt_aleph0)
      have : ¬ i + 1 ≤ d' := fun a => h' ⟨d', pc, by exact_mod_cast a⟩
      norm_cast at l ⊢
      omega
  obtain ⟨c, p, l⟩ := this n le_rfl
  exact (hb n le_rfl c p).not_ge l
end detIdentity_2
section supportMemIdeal
variable {k F K L σ σ' ι : Type} [Field k] [CharZero k] [Field F] [Field K] [Field L] [Algebra k K] [Algebra k L] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype ι]
def W (τ : K →ₐ[k] MvPowerSeries σ K) (m : ℕ) (u c : ι → K) : Prop := ∀ β : σ →₀ ℕ, β.degree < m → ∑ i, coeff β (τ (u i)) * c i = 0
def R (τ : K →ₐ[k] MvPowerSeries σ K) (U : Submodule k K) (a : ℕ) (L : Type) [Field L] [Algebra k L] (x x' : K →ₐ[k] L) : Prop :=
  ∀ j > 0, ∀ (m : ℕ) (u c : Fin m → K), range u ⊆ (U ^ j :) → W τ (a * j) u c → ∑ i, x' (u i) * x (c i) = 0
variable (valuationBound_4 : UniformBoundsCondition_4) {t : σ → K} {D : σ → Derivation k K K} {τ : K →ₐ[k] MvPowerSeries σ K} (T : SubringDerivationMvPowerSeriesData t D τ) {U : Submodule k K} {a b m : ℕ} {x x' x'' : K →ₐ[k] L}
omit [CharZero k] [Fintype σ] [DecidableEq σ] in
theorem R.mono (h : R τ U a L x x') (l : a ≤ b) : R τ U b L x x' := fun j p m u c q w => h j p m u c q fun β s => w β (s.trans_le (Nat.mul_le_mul_right j l))
include T
omit [Fintype σ] in
theorem coeffEqZero_126 (u : ι → K) (h : ∀ c, W τ m c u → ∑ i, x' (u i) * x (c i) = 0) (n : ℕ) : ∀ α : σ →₀ ℕ, α.degree = n → ∀ c, W τ (m + n) c u → ∑ i, x' (u i) * x (coeff α (τ (c i))) = 0 := by
  induction n with
  | zero =>
    intro α e c w
    obtain rfl := (Finsupp.degree_eq_zero_iff α).1 e
    simp only [coeff_zero_eq_constantCoeff_apply, T.const]
    exact h c w
  | succ n ih =>
    intro α e c w
    obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 (show α ≠ 0 from fun h => by simp [h] at e)
    obtain ⟨α, rfl⟩ : ∃ α', α = α' + Finsupp.single l 1 := ⟨α - Finsupp.single l 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hl))).symm⟩
    have dg : ∀ β : σ →₀ ℕ, (β + Finsupp.single l 1).degree = β.degree + 1 := fun β => by rw [map_add, Finsupp.degree_single]
    have h1 := ih α (by have := dg α; omega) (fun i => D l (c i)) fun β s => by
      simp only [T.aevalEqPolynomial, mul_assoc, ← Finset.mul_sum]
      rw [w _ (by have := dg β; omega), mul_zero]
    have _i := zeroLocusGt k K
    simp only [T.aevalEqPolynomial, map_mul, mul_left_comm _ (x ((α l : K) + 1)), ← Finset.mul_sum] at h1
    exact (mul_eq_zero.1 h1).resolve_left ((map_ne_zero x).2 (Nat.cast_add_one_ne_zero _))
include valuationBound_4
theorem W.symm {u c : ι → K} (h : W τ m u c) : W τ m c u :=
  valuationBound_4 k K K K σ σ ι t D τ t D τ (AlgHom.id k K) (AlgHom.id k K) c u m T T fun α s => (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (h α s)
theorem orderIffAlgebraMap [Algebra k F] [Algebra F K] [IsScalarTower k F K] {t' : σ' → F} {D' : σ' → Derivation k F F} {τ' : F →ₐ[k] MvPowerSeries σ' F} (T' : SubringDerivationMvPowerSeriesData t' D' τ') (u : ι → K) (c : ι → F) :
    (m : ℕ∞) ≤ (freeAlgebraLePow τ' u c).order ↔ W τ m u fun i => algebraMap F K (c i) := by
  have cs : ∀ α, coeff α (freeAlgebraLePow τ' u c) = ∑ i, u i * algebraMap F K (coeff α (τ' (c i))) := fun α => by simp only [freeAlgebraLePow, map_sum, coeff_C_mul, coeff_map]
  refine ⟨fun h => valuationBound_4 k K K F σ σ' ι t D τ t' D' τ' (AlgHom.id k K) (IsScalarTower.toAlgHom k F K) u c m T T' fun α s => (cs α).symm.trans (coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast s) h)),
    fun h => nat_le_order fun α s => (cs α).trans ((Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans
      (valuationBound_4 k K F K σ' σ ι t' D' τ' t D τ (IsScalarTower.toAlgHom k F K) (AlgHom.id k K) c u m T' T (fun β s => (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (h β s)) α s))⟩
theorem R.supportMemIdeal (h : R τ U a L x x') {j : ℕ} (p : 0 < j) {u c : Fin m → K} (q : range u ⊆ (U ^ j :)) (w : W τ (2 * a * j) u c) (β : σ →₀ ℕ) (s : β.degree < a * j) :
    ∑ i, x' (coeff β (τ (u i))) * x (c i) = 0 :=
  valuationBound_4 k L K K σ σ _ t D τ t D τ x' x u c (a * j) T T (fun α s => coeffEqZero_126 T u (fun c w => h j p m u c q (w.symm valuationBound_4 T)) _ α rfl c fun β s' => w.symm valuationBound_4 T β (by rw [mul_assoc]; omega)) β s
theorem R.trans (h : R τ U a L x x') (h' : R τ U a L x' x'') : R τ U (2 * a) L x x'' := fun j p m u c q w => by
  let _i : Algebra K L := x'.toRingHom.toAlgebra
  refine gramEqDet (F := K) (RingHom.id L) (fun i => x'' (u i)) (fun i => x (c i)) fun φ => h' j p m u _ q fun β s => ?_
  have := congrArg φ (h.supportMemIdeal valuationBound_4 T p q w β s)
  rw [map_sum, map_zero] at this
  exact (Finset.sum_congr rfl fun i _ => (φ.map_smul _ _).symm).trans this
end supportMemIdeal
theorem existsIsTranscendenceBasisCardinal (valuationBound_4 : UniformBoundsCondition_4) {k F K L A E σ' : Type} [Field k] [CharZero k] [Field F] [Field K] [Field L] [Field A] [Field E] [Algebra k K] [Algebra k L] [Fintype σ'] [DecidableEq σ'] {n d a b : ℕ}
    {t : Fin n → K} {D : Fin n → Derivation k K K} {τ : K →ₐ[k] MvPowerSeries (Fin n) K} (T : SubringDerivationMvPowerSeriesData t D τ) {U : Submodule k K} {x x' : K →ₐ[k] L}
    [Algebra k F] [Algebra F K] [IsScalarTower k F K] [Algebra k A] [Algebra A E] [Algebra k E] [IsScalarTower k A E] [Algebra.IsAlgebraic A E] [Algebra F E] [IsScalarTower k F E]
    [Algebra E L] [Algebra A L] [IsScalarTower A E L] [Algebra F L] [IsScalarTower F E L] (ε : K ≃ₐ[k] A) (hε : ∀ a, x a = algebraMap E L (algebraMap A E (ε a))) (j' : K →ₐ[F] L) (hj : ∀ a, x' a = j' a)
    (equivFinInProof : NumberFieldHeightOneSpectrum F K) (natStarIdentityGt : Algebra.trdeg F K = d) (hd : d ≤ Algebra.trdeg A (adjoin A (range j'))) (r : R τ U b L x x') (differentiableOnIdentity : a ≤ b)
    (valuationBound : ∀ (L : Type) [Field L] [Algebra k L] (x x' : K →ₐ[k] L), R τ U (2 * b) L x x' → rtImpl x x' ≤ d)
    {t' : σ' → F} {D' : σ' → Derivation k F F} {τ' : F →ₐ[k] MvPowerSeries σ' F} (T' : SubringDerivationMvPowerSeriesData t' D' τ') : RangeOrderCondition τ' U a := by
  intro L' _ _ y f H
  have _i := zeroLocusGt k F
  obtain ⟨κ, z, hz⟩ := exists_isTranscendenceBasis' F K
  have detBound := hz.cardinalMk_eq_trdeg.trans natStarIdentityGt
  have _i : Finite κ := lt_aleph0_iff_finite.1 (detBound ▸ natCast_lt_aleph0)
  refine topEqAlg (E := E) ε T.tb natStarIdentityGt y f fun M _ _ j i' x₁ castGt hx => valuationBound M _ _ fun l p m u c q w => ?_
  simp only [hx]
  refine gramEqDet (F := F) j.toRingHom (fun i => i' (y (u i))) (fun i => algebraMap A E (ε (c i))) fun φ => ?_
  have h1 := H l p m u (fun i => φ (algebraMap A E (ε (c i)))) q ((orderIffAlgebraMap valuationBound_4 T T' _ _).2 fun β s =>
    finSuccEquivGtScalarColumnImage (A := A) equivFinInProof j' hz (detBound.trans_le hd) (fun i => coeff β (τ (u i))) (fun i => algebraMap A E (ε (c i))) (by
      simpa only [hε, hj] using r.supportMemIdeal valuationBound_4 T p q w β (s.trans_le (Nat.mul_le_mul_right l differentiableOnIdentity))) φ)
  have h2 := congrArg i' h1
  simp only [map_sum, map_mul, map_zero, ← castGt] at h2
  exact h2
theorem completionIdentity (valuationBound_4 : UniformBounds.UniformBoundsCondition_4) (fib : UniformBounds.IdealMvPolynomialCondition_3) : UniformBounds.OrderIntermediateFieldCondition := by
  intro k K _ _ _ _ hg n t D τ U T _ a ha ⟨s, ⟨m, u, c, hu, e⟩, s0, topIdentity_2⟩
  subst e
  have matrixInProof_26 : Algebra.trdeg k K = n := T.tb.cardinalMk_eq_trdeg.symm.trans (mk_fin n)
  have lt : ∀ (L : Type) [Field L] [Algebra k L] (x x' : K →ₐ[k] L), R τ U (2 ^ n * a) L x x' → rtImpl x x' < n := fun L _ _ x x' r => by
    refine lt_of_not_ge fun l => s0 (order_eq_top_iff.1 (ENat.eq_top_iff_forall_ge.2 fun N => (orderIffAlgebraMap valuationBound_4 T T u c).2 fun β _ => x.injective ?_))
    have h := r 1 one_pos m u c (by rwa [pow_one]) (by rw [mul_one]; exact (orderIffAlgebraMap valuationBound_4 T T u c).1 topIdentity_2)
    have h1 := finSuccEquivGtScalarColumnImage (A := x.fieldRange) (E := x.fieldRange) hg x' T.tb ((mk_fin n).trans_le l) u (fun i => ⟨x (c i), c i, rfl⟩) h
    have h2 := gramEqDet (F := k) (algebraMap x.fieldRange L) (fun i => x (coeff β (τ (u i)))) (fun i => ⟨x (c i), c i, rfl⟩) fun φ => by
      have := congrArg (fun a => x (coeff β (τ a))) (h1 φ)
      simp only [map_sum, map_mul, map_zero, AlgHom.commutes, MvPowerSeries.algebraMap_apply, coeff_mul_C] at this
      exact this
    exact ((map_sum x _ _).trans ((Finset.sum_congr rfl fun i _ => map_mul x _ _).trans h2)).trans (map_zero x).symm
  obtain ⟨i, d, totalDegreeIffEval, ⟨L, _, _, x, x', r, fractionRingAlgebraMap⟩, valuationBound⟩ := logPos_2 (fun i c => ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (x x' : K →ₐ[k] L), R τ U (2 ^ i * a) L x x' ∧ rtImpl x x' = c) n
    ⟨_, K, inferInstance, inferInstance, AlgHom.id k K, AlgHom.id k K, fun j p m u c _ w => by
      simpa only [coeff_zero_eq_constantCoeff_apply, T.const, AlgHom.id_apply] using w 0 (by rw [map_zero]; positivity), rfl⟩
    (by rintro i l _ ⟨L, _, _, x, x', r, rfl⟩; exact lt L x x' (r.mono (Nat.mul_le_mul_right a (Nat.pow_le_pow_right two_pos l))))
  have hMem_32 : ∀ (L : Type) [Field L] [Algebra k L] (x x' : K →ₐ[k] L), R τ U (2 * (2 ^ i * a)) L x x' → rtImpl x x' ≤ d := fun L _ _ x x' r =>
    valuationBound _ ⟨L, _, _, x, x', r.mono (by rw [pow_succ', mul_assoc]), rfl⟩
  obtain ⟨F, equivFinInProof, natStarIdentityGt, relIntermediateField⟩ := fib k K T.fg (R τ U (2 ^ i * a)) (R τ U (2 * (2 ^ i * a))) d (fun L L' _ _ _ _ α x x' => by
    simp only [R, AlgHom.comp_apply, ← map_mul, ← map_sum, _root_.map_eq_zero]) (fun L _ _ x x' => ⟨fun x'' p q => p.trans valuationBound_4 T q, hMem_32 L x x'⟩) L x x' r fractionRingAlgebraMap
  refine ⟨F, fun e => ?_, equivFinInProof, fun q t' D' τ' T' => ⟨?_, fun b cp j p s ⟨m, u, c, hu, e⟩ s0 => ?_⟩⟩
  · subst e
    have e3Impl := rootVojtaConjecture k (⊥ : IntermediateField k K) K
    rw [(botEquiv k K).trdeg_eq, trdeg_eq_zero (R := k) (A := k), zero_add, natStarIdentityGt, matrixInProof_26] at e3Impl
    exact totalDegreeIffEval.ne (by exact_mod_cast e3Impl)
  · let E := algebraicClosure x.fieldRange L
    let _i : Algebra F L := (x'.toRingHom.comp (algebraMap F K)).toAlgebra
    let _i : Algebra F E := ((algebraMap F L).codRestrict E fun a => mem_algebraicClosure_iff.2 (relIntermediateField a.1 a.2)).toAlgebra
    have _i : IsScalarTower F E L := .of_algebraMap_eq fun _ => rfl
    have _i : IsScalarTower k F E := .of_algebraMap_eq fun a => Subtype.ext (x'.commutes a).symm
    exact existsIsTranscendenceBasisCardinal valuationBound_4 T (E := E) (F := F) x.equivFieldRange (fun _ => rfl) ⟨x'.toRingHom, fun _ => rfl⟩ (fun _ => rfl) equivFinInProof natStarIdentityGt fractionRingAlgebraMap.ge r (Nat.le_mul_of_pos_left a (by positivity)) hMem_32 T'
  · subst e
    have zMod_11 : (freeAlgebraLePow τ' u c).order = (freeAlgebraLePow τ u fun i => algebraMap F K (c i)).order := ENat.eq_of_forall_natCast_le_iff fun N => (orderIffAlgebraMap valuationBound_4 T T' u c).trans (orderIffAlgebraMap valuationBound_4 T T u _).symm
    exact zMod_11 ▸ cp j p _ ⟨m, u, _, hu, rfl⟩ fun h => s0 (order_eq_top_iff.1 (zMod_11.trans (order_eq_top_iff.2 h)))
end UniformBounds.ForallMemRangeFinParamTheory
