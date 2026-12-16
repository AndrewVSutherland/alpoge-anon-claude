import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open IntermediateField Module
open scoped NNReal Classical

namespace LtMulEdivSelfAddMulEdivSelfLeTheory

open Finset

variable {L K X : Type} [Field L] [Field K] [Algebra L K] [IrreducibleSubmoduleCondition L K] [AddCommGroup X] [Module L X]
  [Module.Finite L X]

theorem aevalEqRange (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl L K) (l : X →ₗ[L] K) (m : ℤ) (U : Submodule L X)
    (h : ∀ u ∈ U, P.oneLeFinrank m (l u)) (k : ℕ) :
    ∃ U' ≤ U, finrank L U ≤ finrank L U' + k ∧ ∀ u ∈ U', P.oneLeFinrank (m + k) (l u) := by
  induction k with
  | zero => exact ⟨U, le_rfl, le_rfl, by simpa using h⟩
  | succ k ih =>
    obtain ⟨U', h1, h2, h3⟩ := ih
    have z0 := P.aevalIffNeZero hC.ratFunc_3
    have aevalMembership : ∀ n : ℤ, P.oneLeFinrank n (P.aevalIff_4 ^ n) := fun n =>
      .inr (by rw [P.valuationIdentityIdentity hC.unfoldVAdd z0, P.evalIdentity_6 hC.ratFunc_3, mul_one])
    have reg : ∀ u : U', P.oneLeFinrank 0 (l u * P.aevalIff_4 ^ (-(m + k))) := fun u =>
      add_neg_cancel (m + k) ▸ P.algebraMapInProof_3 hC.unfoldVAdd (h3 u u.2) (aevalMembership _)
    let f : U' →ₗ[L] L := ⟨⟨fun u => P.val (l u * P.aevalIff_4 ^ (-(m + k))), fun u v => by
      rw [← P.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (reg u) (reg v), ← add_mul, ← map_add]
      rfl⟩, fun c u => by
      simp only [Submodule.coe_smul, map_smul, RingHom.id_apply, smul_eq_mul]
      rw [Algebra.smul_def, mul_assoc, P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
        (P.algebraMapInProof_4 hC.ratFunc c) (reg u), P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]⟩
    refine ⟨(LinearMap.ker f).map U'.subtype, (Submodule.map_subtype_le _ _).trans h1, ?_, ?_⟩
    · have h4 := f.finrank_range_add_finrank_ker
      have h5 := (LinearMap.range f).finrank_le
      rw [finrank_self] at h5
      rw [Submodule.finrank_map_subtype_eq]
      omega
    · rintro _ ⟨u, hu, rfl⟩
      have h4 := P.algebraMapInProof_8 hC.ratFunc_2 (reg u)
      rw [show P.val _ = 0 from hu, map_zero, sub_zero] at h4
      have h5 := P.algebraMapInProof_3 hC.unfoldVAdd h4 (aevalMembership (m + k))
      rw [mul_assoc, ← zpow_add₀ z0, neg_add_cancel, zpow_zero, mul_one] at h5
      exact P.leTransInProof (by push_cast; omega) h5

theorem finrankBound_7 (hC : CardInjectiveSupportMonomialPrimes) {ι : Type} (P : ι → PlaceImpl L K) (l : ι → X →ₗ[L] K) (m : ℤ) (k : ι → ℕ) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ u, (P i).oneLeFinrank m (l i u)) :
    ∃ U : Submodule L X, finrank L X ≤ finrank L U + ∑ i ∈ s, k i ∧ ∀ i ∈ s, ∀ u ∈ U, (P i).oneLeFinrank (m + k i) (l i u) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨U, h1, h2⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    obtain ⟨U', h3, h4, h5⟩ := aevalEqRange hC (P i) (l i) m U (fun u _ => h i (mem_insert_self _ _) u) (k i)
    refine ⟨U', by rw [sum_insert hi]; omega, fun j hj u hu => ?_⟩
    rcases mem_insert.1 hj with rfl | hj
    · exact h5 u hu
    · exact h2 j hj u (h3 hu)

theorem integralIdentityEqDet_2 {Ω V : Type} [Field Ω] (b : Valuation Ω ℝ≥0)
    [AddCommGroup V] [Module Ω V] (h : ContinuousEtaleCoordinatesCondition Ω V V b) {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    {g : Matrix (Fin r) (Fin r) Ω} (hg : g.det ≠ 0) (on : UnivSupCondition b ν fun i => ∑ j, g i j • e j) :
    logLeNatAbs (integralIdentity Ω ν e) = -logLeNatAbs (b g.det) ∧
      Submodule.span Ω (Set.range fun i => ∑ j, g i j • e j) = .span Ω (Set.range e) := by
  have e1 : ∀ i, ∑ j, g⁻¹ i j • ∑ k, g j k • e k = e i := fun i => by
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    simp [← sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (Ne.isUnit hg), Matrix.one_apply]
  have := h.integralIdentityEqProd ν r _ g⁻¹ on
  simp only [e1] at this
  refine ⟨by rw [this, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, logInvEq],
    le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩ <;> rintro _ ⟨i, rfl⟩
  · exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · exact e1 i ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem sBound_15 {N : Type} [Field N] (b : Valuation N ℝ≥0) {r : ℕ} (h : ContinuousEtaleCoordinatesCondition N (Fin r → N) (Fin r → N) b)
    (μ : (Fin r → N) → ℝ≥0) (g : Matrix (Fin r) (Fin r) N) (hg : UnivSupCondition b μ g) :
    g.det ≠ 0 ∧ ∃ (l : Fin r → (Fin r → N) →ₗ[N] N) (c : Fin r → N), (∀ i, c i ≠ 0) ∧
      logLeNatAbs (b g.det) = ∑ i, logLeNatAbs (b (c i)) ∧ (∀ a s, (∀ i, b (a i) ≤ s) → ∀ i, b (l i a) ≤ s) ∧
      ∀ a s, (∀ i, b (l i a / c i) ≤ s) → μ a ≤ s := by
  have row : ∀ g : Matrix (Fin r) (Fin r) N, (fun i => ∑ j, g i j • (Pi.single j 1 : Fin r → N)) = g := fun g => by
    ext i j
    simp [Finset.sum_apply, Pi.single_apply]
  have dt : ∀ {μ} {g : Matrix (Fin r) (Fin r) N}, UnivSupCondition b μ g → g.det ≠ 0 := fun h =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 h.linearIndependentGtPow)).ne_zero
  have polynomialMvPolynomial_3 : ∀ {μ} {g : Matrix (Fin r) (Fin r) N}, UnivSupCondition b μ g →
      logLeNatAbs (integralIdentity N μ fun j => Pi.single j 1) = -logLeNatAbs (b g.det) := fun k =>
    (integralIdentityEqDet_2 b h (dt k) (by rwa [row])).1
  have sp : ∀ {μ} {g : Matrix (Fin r) (Fin r) N}, UnivSupCondition b μ g → PeriodPairMatrixPrimData b μ ⊤ := fun k =>
    ⟨r, _, Submodule.eq_top_of_finrank_eq (by rw [PeriodPairMatrixPrimData.finrankIdentity_3 k rfl]; simp), k⟩
  have hasFDerivAtIdentity : UnivSupCondition b (fun a => univ.sup fun i => b (a i)) (1 : Matrix (Fin r) (Fin r) N) := fun a => by
    simp [Finset.sum_apply, Matrix.one_apply]
  obtain ⟨r', f, c, f1, f2, f3Impl, -⟩ := h.common _ μ ⊤ (sp hasFDerivAtIdentity) (sp hg)
  obtain rfl : r = r' := by simpa using PeriodPairMatrixPrimData.finrankIdentity_3 f2 f1
  have c0 : ∀ i, c i ≠ 0 := fun i e => f3Impl.linearIndependentGtPow.ne_zero i (by rw [e, zero_smul])
  let B := Basis.mk f2.linearIndependentGtPow f1.ge
  have hB : ∀ a, ∑ i, B.coord i a • f i = a := fun a => by simpa [B] using B.sum_repr a
  refine ⟨dt hg, B.coord, c, c0, ?_, fun a s ha i => ?_, fun a s ha => ?_⟩
  · have h1 := (polynomialMvPolynomial_3 hg).symm.trans (polynomialMvPolynomial_3 (g := .of fun i j => c i * Matrix.of f i j) f3Impl)
    have h2 := (polynomialMvPolynomial_3 hasFDerivAtIdentity).symm.trans (polynomialMvPolynomial_3 (g := .of f) f2)
    rw [Matrix.det_mul_column, map_mul, map_prod, mulBoundInProof_5 (prod_ne_zero_iff.2 fun i _ => b.ne_zero_iff.2 (c0 i))
      (b.ne_zero_iff.2 (dt (g := .of f) f2)), prodEqSum _ _ fun i _ => b.ne_zero_iff.2 (c0 i)] at h1
    rw [Matrix.det_one, map_one, valueEqZero_15] at h2
    linarith
  · have := f2 fun i => B.coord i a
    rw [hB] at this
    exact ((le_sup (f := fun i => b (B.coord i a)) (mem_univ i)).trans_eq this.symm).trans
      (Finset.sup_le fun i _ => ha i)
  · have := f3Impl fun i => B.coord i a / c i
    simp only [smul_smul, div_mul_cancel₀ _ (c0 _), hB] at this
    exact this.trans_le (Finset.sup_le fun i _ => ha i)

end LtMulEdivSelfAddMulEdivSelfLeTheory

set_option maxHeartbeats 800000 in
open LtMulEdivSelfAddMulEdivSelfLeTheory Finset in
theorem matrixCur : ValuationConditionVSubmodule_2 := by
  intro hN hM hC _ hB hL L Ω _ _ _ t hb N
  have matrixInProof_89 := hM L Ω t hb
  obtain ⟨cur, π, πs, algebraicNumbersOfBijective, hMulIdentity_63, hAlgebraMapMemM, -⟩ := matrixInProof_89.maximalIdealEqLog N
  have fin := N.2
  have mvPolynomialInProof : (0 : ℝ) < finrank L⟮t⟯ N.1 := Nat.cast_pos.2 finrank_pos
  refine ⟨(genusImpl L N.1 + 1) / finrank L⟮t⟯ N.1, fun V _ _ ν r e tendstoGtAtTop li ⟨rat, oneLtLog⟩ ad => ?_⟩
  obtain ⟨-, mv, -, iffExistsCongrPolynomial⟩ := hB L Ω t hb V V V ν r e ad li
  let B : FieldPointAbsoluteValueStrictData L t → ℤ → ℝ≥0 := fun b m => ⟨Real.exp (-(m * b.mvPolynomialIdentity N)), (Real.exp_pos _).le⟩
  have linearIndependentInProof_56 : ∀ b m, logLeNatAbs (B b m) = m * b.mvPolynomialIdentity N := fun b m => by
    change -Real.log (Real.exp _) = _
    rw [Real.log_exp, neg_neg]
  have ge : ∀ (b : FieldPointAbsoluteValueStrictData L t) m (x : N.1), (π b).oneLeFinrank m x ↔ b.1 x ≤ B b m := fun b m x => by
    rcases eq_or_ne x 0 with rfl | h
    · simp [PlaceImpl.oneLeFinrank]
    have h1 : (0 : ℝ) < b.1 x := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (b.1.ne_zero_iff.2 (by simpa using h)))
    rw [(π b).valuationIdentityIff h, ← NNReal.coe_le_coe, show (B b m : ℝ) = Real.exp _ from rfl,
      ← Real.log_le_iff_le_exp h1, le_neg, ← logLeNatAbs, hMulIdentity_63, mul_le_mul_iff_left₀ (matrixInProof_89.valuationIdentity_2 N b).1, Int.cast_le]
  have comb : ∀ (a : Fin r → Ω) (g : Matrix (Fin r) (Fin r) Ω),
      ∑ i, a i • ∑ j, g i j • e j = ∑ j, (∑ i, a i * g i j) • e j := fun a g => by
    simp only [smul_sum, smul_smul, sum_smul]
    exact sum_comm
  have loc : ∀ P : PlaceImpl L N.1, ∃ (l : Fin r → (Fin r → N.1) →ₗ[N.1] N.1) (o : Fin r → ℤ),
      (∀ a m, (∀ i, P.oneLeFinrank m (a i)) → ∀ i, P.oneLeFinrank m (l i a)) ∧ ∀ b, π b = P →
        logLeNatAbs (integralIdentity Ω (ν b) e) = -(∑ i, o i : ℤ) * b.mvPolynomialIdentity N ∧
        ∀ a m, (∀ i, P.oneLeFinrank (m + o i) (l i a)) → ν b (∑ i, (a i : Ω) • e i) ≤ B b m := fun P => by
    obtain ⟨b, rfl⟩ := πs P
    obtain ⟨g, g1, g2⟩ := oneLtLog b
    obtain ⟨g, rfl⟩ : ∃ g' : Matrix (Fin r) (Fin r) N.1, (algebraMap N.1 Ω).mapMatrix g' = g :=
      ⟨fun i j => ⟨_, g1 i j⟩, rfl⟩
    obtain ⟨d0, l, c, c0, s1, s2, s3Impl⟩ := sBound_15 (b.1.comap (algebraMap N.1 Ω)) (hN _ _ _ _)
      (fun a => ν b (∑ i, (a i : Ω) • e i)) g fun a => by
        refine Eq.trans (congrArg (ν b) ?_) (g2 fun i => a i)
        rw [comb]
        simp [Finset.sum_apply]
    refine ⟨l, fun i => (π b).valuationIdentity (c i), fun a m h i => (ge _ _ _).2 (s2 a _ (fun i => (ge _ _ _).1 (h i)) i),
      fun b' h => ?_⟩
    have statement_eq_proof_type := (algebraicNumbersOfBijective b b').1 h.symm
    obtain ⟨γ, hγ⟩ := matrixInProof_89.conj N b b' statement_eq_proof_type
    have hu : b'.mvPolynomialIdentity N = b.mvPolynomialIdentity N := by
      obtain ⟨z, hz⟩ := hC.ratFunc_3 L N.1 (π b)
      simpa [h, hz] using (hMulIdentity_63 b' z).symm.trans ((congrArg logLeNatAbs (statement_eq_proof_type z z.2).symm).trans (hMulIdentity_63 b z))
    refine ⟨?_, fun a m ha => ?_⟩
    · rw [(integralIdentityEqDet_2 b'.1 (hN _ _ _ _) (g := (algebraMap N.1 Ω).mapMatrix g) (by
        rw [← RingHom.map_det]; exact (_root_.map_ne_zero _).2 d0) fun a => by
          rw [comb, rat γ b b' hγ]
          simp only [map_sum, map_mul, hγ (a _), RingHom.mapMatrix_apply, Matrix.map_apply, AlgEquiv.commutes]
          exact (congrArg (ν b) (comb _ _).symm).trans (g2 fun i => γ (a i))).1, ← RingHom.map_det, hu,
        Int.cast_sum, neg_mul, sum_mul]
      exact congrArg _ (((congrArg logLeNatAbs (statement_eq_proof_type _ g.det.2).symm).trans s1).trans (sum_congr rfl fun i _ => hMulIdentity_63 b _))
    · rw [rat γ b b' hγ, show B b' m = B b m from NNReal.eq (congrArg (fun x => Real.exp (-(m * x))) hu)]
      refine (le_of_eq (congrArg (ν b) (sum_congr rfl fun i _ => congrArg (· • e i) (γ.commutes (a i))))).trans
        (s3Impl a _ fun i => (ge b m (l i a / c i)).1 ?_)
      simpa [div_eq_mul_inv] using (π b).algebraMapInProof_3 hC.unfoldVAdd (ha i) (.inr ((π b).orderIdentity hC.unfoldVAdd (c0 i)).ge)
  choose l o l1 l2Impl using loc
  obtain ⟨s, hs⟩ := matrixInProof_89.finite N _ iffExistsCongrPolynomial
  obtain ⟨P₀⟩ := (hC.ratFunc_8 L N.1).nonempty
  obtain ⟨S, S0, S1⟩ : ∃ S : Finset (PlaceImpl L N.1), P₀ ∈ S ∧ ∀ b, π b ∉ S → UnivSupCondition b.1 (ν b) e :=
    ⟨insert P₀ (s.image π), mem_insert_self _ _, fun b h => (hs b).resolve_right fun ⟨b', h1, h2⟩ =>
      h (mem_insert_of_mem (mem_image.2 ⟨b', h1, ((algebraicNumbersOfBijective b b').2 h2).symm⟩))⟩
  have ind : ∀ {R : Type} [AddCommMonoid R] (f : PlaceImpl L N.1 → R) P,
      (∑ Q ∈ S, Finsupp.single Q (f Q)) P = if P ∈ S then f P else 0 := fun f P => by
    simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  have tot : ∀ {R : Type} [AddCommMonoid R] (f : PlaceImpl L N.1 → R),
      (∑ Q ∈ S, Finsupp.single Q (f Q)).sum (fun _ x => x) = ∑ Q ∈ S, f Q := fun f => by
    rw [← Finsupp.sum_finset_sum_index (fun _ => rfl) fun _ _ _ => rfl]
    simp
  have dA : integralIdentity_2 ν (.span Ω (Set.range e)) = -(∑ P ∈ S, ∑ i, o P i : ℤ) / finrank L⟮t⟯ N.1 := by
    rw [mv, Int.cast_sum, ← sum_neg_distrib, ← tot, ← (hAlgebraMapMemM _).2]
    refine congrArg eNNRealLeBall (funext fun b => ?_)
    rw [ind]
    split_ifs with h
    · exact (l2Impl _ b rfl).1
    · simpa [Matrix.one_apply, valueEqZero_15] using congrArg logLeNatAbs ((hN Ω V V b.1).integralIdentityEqProd _ _ _ 1 (S1 b h))
  generalize hD : ∑ P ∈ S, ∑ i, o P i = D at dA
  have r1 : (0 : ℤ) < r := by exact_mod_cast tendstoGtAtTop
  have n1 := Int.mul_ediv_self_le (x := -D - r * genusImpl L N.1) r1.ne'
  have n2Impl := Int.lt_mul_ediv_self_add (x := -D - r * genusImpl L N.1) r1
  generalize (-D - r * genusImpl L N.1) / r = n at n1 n2Impl
  obtain ⟨c, c1, c2⟩ : ∃ c : ℤ, 2 * genusImpl L N.1 ≤ c ∧
      ∀ p ∈ S ×ˢ univ, 0 ≤ c + (Finsupp.single P₀ n p.1 + o p.1 p.2) := by
    obtain ⟨c, hc⟩ := ((S ×ˢ univ).image fun p => -(Finsupp.single P₀ n p.1 + o p.1 p.2)).exists_le
    exact ⟨max _ c, le_max_left _ _, fun p hp => by have := hc _ (mem_image_of_mem _ hp); omega⟩
  let E : EqnLocallyOpensToBaseData L N.1 := ∑ Q ∈ S, .single Q c
  have contDiffAtInProof : E.asIdealEqP = S.card * c := (tot _).trans (by simp)
  have S2Impl : (1 : ℤ) ≤ S.card := by exact_mod_cast card_pos.2 ⟨_, S0⟩
  have rk := hC.ratFunc_10 L N.1 E (by nlinarith)
  have := hC.ratFunc_5 L N.1 E
  have : Module.Free L (pImpl L E) := .of_divisionRing L _
  have mem : ∀ (u : Fin r → pImpl L E) i (P : PlaceImpl L N.1), P.oneLeFinrank (-if P ∈ S then c else 0) (u i).1 := fun u i P =>
    ind (fun _ => c) P ▸ (hC.placeCondition _ _ _ _).1 (u i).2 P
  obtain ⟨U, u1, primrecGtUnpair⟩ := finrankBound_7 hC (X := Fin r → pImpl L E) (fun p : PlaceImpl L N.1 × Fin r => p.1)
    (fun p => (l p.1 p.2).restrictScalars L ∘ₗ (pImpl L E).subtype.compLeft (Fin r)) (-c)
    (fun p => (c + (Finsupp.single P₀ n p.1 + o p.1 p.2)).toNat) (S ×ˢ univ) fun p hp u =>
      l1 _ _ _ (fun i => by simpa [(mem_product.1 hp).1] using mem u i p.1) _
  have logLeFinrank : ((∑ p ∈ S ×ˢ univ, (c + (Finsupp.single P₀ n p.1 + o p.1 p.2)).toNat : ℕ) : ℤ) =
      r * (S.card * c) + r * n + D := by
    rw [Nat.cast_sum, sum_congr rfl fun p hp => Int.toNat_of_nonneg (c2 p hp), sum_product, ← hD]
    simp [sum_add_distrib, Finsupp.single_apply, S0]
    ring
  obtain ⟨u, hu, u0⟩ := U.exists_mem_ne_zero_of_ne_bot (by
    rintro rfl
    rw [finrank_bot, zero_add, finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      ← Nat.cast_le (α := ℤ), logLeFinrank, Nat.cast_mul, rk, contDiffAtInProof] at u1
    linarith)
  have m : ∑ i, ((u i).1 : Ω) • e i ∈ Submodule.span Ω (Set.range e) :=
    sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have z : ∑ i, ((u i).1 : Ω) • e i ≠ 0 := fun h => u0 (funext fun i => by
    simpa using Fintype.linearIndependent_iff.1 li _ h i)
  obtain ⟨s1, m1⟩ := hAlgebraMapMemM (.single P₀ n)
  refine ⟨_, m, z, le_trans ?_ (matrixInProof_89.vInProof.mono matrixInProof_89.both s1 (hL L Ω t hb V V V ν _ _ ad m z).1 fun b => ?_)⟩
  · have r2 : (0 : ℝ) < r := by exact_mod_cast tendstoGtAtTop
    have toNNRealSubmodule : (-D - r * genusImpl L N.1 : ℝ) < r * n + r := by exact_mod_cast n2Impl
    rw [m1, dA, Finsupp.sum_single_index rfl, div_right_comm, ← sub_div]
    refine div_le_div_of_nonneg_right (sub_le_iff_le_add.2 ((div_le_iff₀ r2).2 ?_)) mvPolynomialInProof.le
    linarith
  · have pos : 0 < ν b (∑ i, ((u i).1 : Ω) • e i) := pos_iff_ne_zero.2 fun h => z (by
      obtain ⟨r', f, f1, f2⟩ := ad.1 b
      obtain ⟨a, ha⟩ := UnivSupCondition.yMemSubmodule_2 _ (f1.ge m)
      have := ((f2 a).symm.trans (congrArg (ν b) ha.symm)).trans h
      rw [ha]
      exact sum_eq_zero fun i _ => by
        rw [b.1.zero_iff.1 (le_zero_iff.1 ((le_sup (f := fun i => b.1 (a i)) (mem_univ i)).trans_eq this)), zero_smul])
    refine le_trans (le_of_eq ?_) (negLeNegIffLogLeLogLe pos (y := B b (Finsupp.single P₀ n (π b))) ?_)
    · simp [linearIndependentInProof_56, Finsupp.single_apply]
    by_cases h : π b ∈ S
    · refine (l2Impl _ b rfl).2 (fun i => (u i).1) _ fun i => ?_
      have h1 := mem_product.2 (show (π b, i).1 ∈ S ∧ (π b, i).2 ∈ univ from ⟨h, mem_univ i⟩)
      have := primrecGtUnpair _ h1 u hu
      rwa [Int.toNat_of_nonneg (c2 _ h1), neg_add_cancel_left] at this
    · rw [S1 b h, Finsupp.single_eq_of_ne (show π b ≠ P₀ from fun e => h (e ▸ S0))]
      exact Finset.sup_le fun i _ => (ge _ _ _).1 (by simpa [h] using mem u i (π b))

end Arithmetic.FunctionFieldCurves
