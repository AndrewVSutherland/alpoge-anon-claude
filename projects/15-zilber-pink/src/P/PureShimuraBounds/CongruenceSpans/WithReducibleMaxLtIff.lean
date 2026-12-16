import P.PureShimuraBounds.EffectiveWitnesses.DynamicalSetting
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.IntegralShimuraModels.IntegralExpansions.Count

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds
open AckLeAckLtAckRightTheory Matrix
variable {F : ℕ → ℕ} (g : submoduleCompletion F) {R : ℕ}
include g
theorem submoduleCompletion.auxTerm (R : ℕ) : R ≤ F R := (ValInvImpTheory.powIdentity_2 le_rfl).trans (g.le R)
theorem submoduleCompletion.iterateAttributeLe {j : ℕ} (h : j ≤ 9 := by decide) : A j R ≤ F R := (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe h).trans (g.le R)
theorem submoduleCompletion.valuationBound (j : ℕ) (h : j ≤ 99 := by decide) : F^[j] R ≤ casesZero F R := Function.monotone_iterate_of_id_le g.auxTerm h R
theorem submoduleCompletion.subMemSubmodule (b : ContainsSpecialLinearImpl R) : 65536 ≤ R ∧ R ≤ F R ∧ F R ≤ F (F R) ∧ F (F R) ≤ F (F (F R)) ∧ F (F (F R)) ≤ F (F (F (F R))) ∧
    F (F (F (F R))) ≤ F (F (F (F (F R)))) ∧ F (F (F (F (F R)))) ≤ F (F (F (F (F (F R))))) ∧
    F (F (F (F (F (F R))))) ≤ F (F (F (F (F (F (F R)))))) ∧ F (F (F (F (F (F (F R)))))) ≤ F (F (F (F (F (F (F (F R))))))) ∧
    F (F (F (F (F (F (F (F R))))))) ≤ casesZero F R :=
  ⟨b, g.auxTerm _, g.auxTerm _, g.auxTerm _, g.auxTerm _, g.auxTerm _, g.auxTerm _, g.auxTerm _, g.auxTerm _, g.valuationBound 8⟩
variable (R) {a c : ℕ}
theorem submoduleCompletion.mul (x : a ≤ R := by omega) (y : c ≤ R := by omega) (b : 65536 ≤ R := by omega) : a * c ≤ F R := (ValInvImpTheory.evalGtIdentity (j := 0) b x y).trans g.iterateAttributeLe
theorem submoduleCompletion.pow (x : a ≤ R := by omega) (y : c ≤ R := by omega) (b : 65536 ≤ R := by omega) : a ^ c ≤ F R := (ValInvImpTheory.finrankEqSubmodule (j := 0) b x y).trans g.iterateAttributeLe
theorem submoduleCompletion.cardEqAlgebraMap (x : a ≤ R := by omega) (b : 65536 ≤ R := by omega) : a.factorial ≤ F R := (ValInvImpTheory.traceEqZero (j := 0) b x).trans g.iterateAttributeLe
omit g
variable {R} {K : Type} [Field K] {x y : K} {n : Type} [Fintype n] [DecidableEq n]
theorem IsAlgebraicSubringCondition.up (h : IsAlgebraicSubringCondition R x) {R' : ℕ} (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : IsAlgebraicSubringCondition R' x := subringMono h l
theorem M.valuationIdentity_13 (b : ContainsSpecialLinearImpl R) (h : IsAlgebraicSubringCondition R x) (k : IsAlgebraicSubringCondition R y) : IsAlgebraicSubringCondition (A 1 R) (x * y) := subringMono (subringCard_2 h k (PureShimuraBounds.K.P.starIdentity b)) (powBoundUnfold b)
theorem M.addBound_37 (b : ContainsSpecialLinearImpl R) (h : IsAlgebraicSubringCondition R x) (k : IsAlgebraicSubringCondition R y) : IsAlgebraicSubringCondition (A 1 R) (x + y) := subringMono (subringCard_3 h k (PureShimuraBounds.K.P.starIdentity b)) (powBoundUnfold b)
theorem M.subringStarIdentity (b : ContainsSpecialLinearImpl R) {c : ℤ} (h : |c| ≤ 1) : IsAlgebraicSubringCondition R (c : K) := subringInProof_14 (h.trans (by exact_mod_cast PureShimuraBounds.K.P.starIdentity b)) (PureShimuraBounds.K.P.starIdentity b)
theorem M.binaryPolynomialEqMatrix (b : ContainsSpecialLinearImpl R) (c : Fintype.card n ≤ R) {E : Matrix n n K} (h : ∀ i j, IsAlgebraicSubringCondition R (E i j)) : IsAlgebraicSubringCondition (A 3 R) E.det := by
  rw [det_apply']
  have b1Impl := ValInvImpTheory.factorialBound (j := 1) b
  refine subringMono (sumMembership_3 (R := A 2 R) (by rw [Finset.card_univ, Fintype.card_perm]; exact ValInvImpTheory.up (ValInvImpTheory.traceEqZero (j := 0) b c)) fun σ _ => ?_)
    ((powBoundUnfold (ValInvImpTheory.factorialBound b)).trans ValInvImpTheory.addIdentity_4.le)
  exact ValInvImpTheory.addIdentity_4 (j := 1) (k := 1) ▸ M.valuationIdentity_13 b1Impl (M.subringStarIdentity b1Impl (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]))
    (subringMono (prodIffFilter c fun i _ => h _ _) (powBoundUnfold b))
include g
theorem submoduleCompletion.addMemIsUnitNonsingInvIff (h : IsAlgebraicSubringCondition R x) (k : IsAlgebraicSubringCondition R y) (b : 65536 ≤ R := by omega) : IsAlgebraicSubringCondition (F R) (x * y) := subringMono (M.valuationIdentity_13 b h k) g.iterateAttributeLe
theorem submoduleCompletion.divEqMulInvSubmoduleCompletion (h : IsAlgebraicSubringCondition R x) (k : IsAlgebraicSubringCondition R y) (b : 65536 ≤ R := by omega) : IsAlgebraicSubringCondition (F R) (x / y) := div_eq_mul_inv x y ▸ g.addMemIsUnitNonsingInvIff h (subringFderivIdentity k)
theorem submoduleCompletion.leSuccSubring (h : IsAlgebraicSubringCondition R x) (k : IsAlgebraicSubringCondition R y) (b : 65536 ≤ R := by omega) : IsAlgebraicSubringCondition (F R) (x - y) := by
  have := M.addBound_37 (ValInvImpTheory.factorialBound (j := 1) b) (subringMono h (ValInvImpTheory.powIdentity_2 le_rfl)) (M.valuationIdentity_13 b (M.subringStarIdentity (c := -1) b (by simp)) k)
  rw [ValInvImpTheory.addIdentity_4] at this
  simpa [sub_eq_add_neg] using subringMono this g.iterateAttributeLe
theorem submoduleCompletion.analyticAtGtDet {E : Matrix n n K} (h : ∀ i j, IsAlgebraicSubringCondition R (E i j)) (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) : IsAlgebraicSubringCondition (F R) E.det :=
  subringMono (M.binaryPolynomialEqMatrix b c h) g.iterateAttributeLe
theorem submoduleCompletion.valuationSubringGtMul {l m : Type} {E : Matrix l n K} {E' : Matrix n m K} (h : ∀ i j, IsAlgebraicSubringCondition R (E i j)) (k : ∀ i j, IsAlgebraicSubringCondition R (E' i j))
    (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) : ∀ i j, IsAlgebraicSubringCondition (F R) ((E * E') i j) := fun i j =>
  subringMono (sumMembership_3 (R := A 1 R) (ValInvImpTheory.powIdentity_2 c) fun _ _ => M.valuationIdentity_13 b (h _ _) (k _ _)) (((powBoundUnfold (ValInvImpTheory.factorialBound b)).trans ValInvImpTheory.addIdentity_4.le).trans g.iterateAttributeLe)
theorem submoduleCompletion.instInvMatrix {E E' : Matrix n n K} (h : ∀ i j, IsAlgebraicSubringCondition R (E i j)) (e : E' * E = 1) (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) :
    ∀ i j, IsAlgebraicSubringCondition (F R) (E' i j) := fun i j => by
  rw [← inv_eq_left_inv e, inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', adjugate_apply, smul_eq_mul]
  refine subringMono (M.valuationIdentity_13 (ValInvImpTheory.factorialBound b) (subringFderivIdentity (M.binaryPolynomialEqMatrix b c h)) (M.binaryPolynomialEqMatrix b c fun s t => ?_)) (ValInvImpTheory.addIdentity_4.le.trans g.iterateAttributeLe)
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using M.subringStarIdentity (K := K) (c := 1) b (by simp), subringCard (PureShimuraBounds.K.P.starIdentity b), h s t]
end PureShimuraBounds

namespace PureShimuraBounds.M
open PureShimura PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.HeckeFrobenius Matrix AckLeAckLtAckRightTheory
open matrixInProof_3 (valuationSubringInProof DenEqvCondition isAlgebraicIff idealEqFinrank algebraicIndependentEqZero ActValidCondition MvPolynomialIsHomogeneousCondition_4)
variable {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} {a b R R' N : ℕ} {c : ℂ}
theorem pNeNatDegree_3 {q : ℚ} (h : IsAlgebraicSubringCondition R q) : IsAlgebraicSubringCondition R (q : ℂ) := PureShimuraBounds.K.P.algebraMapIff_2 (Rat.castHom ℂ) h
theorem castRingHomIsAlgebraic {K : Type} [CommRing K] {q : ℤ} (h : IsAlgebraicSubringCondition R q) : IsAlgebraicSubringCondition R (q : K) := PureShimuraBounds.K.P.algebraMapIff_2 (Int.castRingHom K) h
theorem rangeIffIsAlgebraic (h : IsAlgebraicSubringCondition R c) : IsAlgebraic ℚ c :=
  let ⟨P, p⟩ := h; IsAlgebraic.extendScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩
theorem zMemAlgebraicNumbers (h : IsAlgebraicSubringCondition R c) : c ∈ AlgebraicNumbersImpl := mem_algebraicClosure_iff.2 (rangeIffIsAlgebraic h)
theorem withReducibleLeRfl (h : IsAlgebraicSubringCondition R c) (l : R ≤ b := by first | with_reducible exact le_rfl | omega) : c ∈ existsSingle_2 b := IntermediateField.subset_adjoin _ _ (subringMono h l)
theorem withReducibleLeRfl_2 (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : existsSingle_2 a ≤ existsSingle_2 b := IntermediateField.adjoin.mono _ _ _ fun _ h => subringMono h l
instance instFiniteDimensionalExistsSingle (b : ℕ) : FiniteDimensional ℚ (existsSingle_2 b) :=
  have := (PureShimuraBounds.K.CastNeZeroValInjectiveTheory.polynomialBUnionRootsFinite b).to_subtype; IntermediateField.finiteDimensional_adjoin fun _ h => (rangeIffIsAlgebraic h).isIntegral
theorem zIdentity_38 {σ : ℂ ≃+* ℂ} (h : ∀ z, IsAlgebraicSubringCondition b z → σ z = z) : ∀ z ∈ existsSingle_2 b, σ z = z := fun _ k =>
  (IntermediateField.adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField σ.toRingHom.toRatAlgHom.commutes)).2 h k
theorem withReducibleLeRfl_5 {V p} (h : InjInjectivePadicValNatData (existsSingle_2 b) V p) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : InjInjectivePadicValNatData (existsSingle_2 a) V p := fun z k => h z (withReducibleLeRfl_2 l k)
section
variable {P Q : ℕ → ValuationSubring ℂ → Prop} {ι : Sort _}
theorem impOnePos (h : Ab a P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : Ab b Q :=
  fun p hp t V v => k p V hp v (h p hp (l.trans_lt t) V v)
theorem withReducibleLeRfl_8 (h : Ab a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : Ab b P := impOnePos h (fun _ _ _ _ => id) l
theorem onePosMulPos (k : ∀ p V, P p V) : Ab b P := fun _ _ _ _ _ => k _ _
theorem maxGt_3 (h : Ab a P) (k : Ab b Q) : Ab (max a b) fun p V => P p V ∧ Q p V :=
  fun p hp t V v => ⟨h p hp (max_lt_iff.1 t).1 V v, k p hp (max_lt_iff.1 t).2 V v⟩
theorem haveIOfFiniteGt {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, Ab b (P i)) : Ab b fun p V => ∀ i, P i p V :=
  fun p hp t V v i => h i p hp t V v
theorem factorialPosNotLe (h : Ab b P) : PrimeValuationSubringCondition P := ⟨_, b.factorial_pos, fun p hp n => h p hp (not_le.1 (mt hp.dvd_factorial.2 n))⟩
theorem impPrimeGt (h : Ab b P) : Bp b fun p v => P p v.V := fun p hp t V v _ => h p hp t V v
theorem impPrimeGt_2 (h : Ab b P) : BsImpl b fun p v => P p v.V := fun p hp t V v _ _ => h p hp t V v
theorem coprimeGtCoprimeLt (N : ℕ) : Ab N fun p _ => N < p := fun _ _ t _ _ => t
theorem coprimeGt_2 (h : 0 < N) : Ab N fun p _ => N.Coprime p := fun _ hp t _ _ => (Nat.coprime_of_lt_prime h.ne' t hp).symm
theorem notDvdOfPosOfLtForAllDataGt (h : 0 < N) : Ab N fun p _ => ¬ p ∣ N := fun _ _ t _ _ => Nat.not_dvd_of_pos_of_lt h t
theorem isFractionRingIsAlgebraicIffMem (h : IsAlgebraicSubringCondition b c) : Ab b fun _ V => c ∈ V := (PureShimuraBounds.K.ForAllDataInProof.denIsIntegral b c h).2.2.2.2.2.1
theorem valuationEqOne_50 (h : IsAlgebraicSubringCondition b c) (z : c ≠ 0) : Ab b fun _ V => V.valuation c = 1 := impOnePos (maxGt_3 (isFractionRingIsAlgebraicIffMem h) (isFractionRingIsAlgebraicIffMem (subringFderivIdentity h))) fun _ V _ _ k =>
  (distLeAdd.T.valuationIffCoeff V k.1).2 fun l => ((distLeAdd.T.maximalIdealIff V).1 l).elim z fun n => n k.2
theorem primeFactorsCardMem (g : submoduleCompletion F) (R n : ℕ) (h : 0 < N) (x : n ≤ R := by omega) (y : N ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    Ab (F R) fun p _ => N ∈ ActValidCondition n p := fun p _ t _ _ => ⟨h, fun l hl d => by
  have := Fact.mk hl
  have lR := (Nat.le_of_dvd h d).trans y
  refine Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hl.pos Nat.card_pos) (lt_of_le_of_lt ?_ t)
  have : Nat.card (GL (Fin n) (ZMod l)) ≤ (l ^ n) ^ n := (Nat.card_le_card_of_injective _ Units.val_injective).trans_eq (by
    simp [Matrix])
  exact (ValInvImpTheory.evalGtIdentity (j := 2) B (ValInvImpTheory.powIdentity_2 lR) (this.trans (ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.finrankEqSubmodule (j := 0) B lR x) (ValInvImpTheory.powIdentity_2 x)))).trans g.iterateAttributeLe⟩
end
section
variable {P Q : ∀ p, valuationSubringInProof p → Prop} {ι : Sort _}
theorem impMulPos (h : Bp a P) (k : ∀ p v, p.Prime → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : Bp b Q :=
  fun p hp t V v w => k p _ hp (h p hp (l.trans_lt t) V v w)
theorem aevalEqAlgebraMap_14 (h : Bp a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : Bp b P := impMulPos h (fun _ _ _ => id) l
theorem maxGt_2 (h : Bp a P) (k : Bp b Q) : Bp (max a b) fun p v => P p v ∧ Q p v :=
  fun p hp t V v w => ⟨h p hp (max_lt_iff.1 t).1 V v w, k p hp (max_lt_iff.1 t).2 V v w⟩
theorem ofFiniteProdPosGt {P : ι → ∀ p, valuationSubringInProof p → Prop} (h : ∀ i, Bp b (P i)) : Bp b fun p v => ∀ i, P i p v := fun p hp t V v w i => h i p hp t V v w
theorem primeImp (h : Bp b P) : BsImpl b P := fun p hp t V v w _ => h p hp t V v w
theorem impPrime (h : Bp b P) : BsImpl b P := primeImp h
theorem primeWithReducible (h : Bp b P) {p} (hp : p.Prime) (v : valuationSubringInProof p) (l : b < p := by omega) : P p v := h p hp l v.V v.lt v.lt
theorem impValuationSubring (h : BsImpl a P) (k : ∀ p v, p.Prime → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : BsImpl b Q :=
  impMulPos h (fun p v hp x s => k p v hp (x (withReducibleLeRfl_5 s l))) l
theorem withReducibleLeRfl_4 (h : BsImpl a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : BsImpl b P := impValuationSubring h (fun _ _ _ => id) l
theorem withReducibleLeRfl_3 (h : BsImpl a P) (k : ∀ p v, p.Prime → b < p → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : BsImpl b Q :=
  fun p hp t V v w s => k p _ hp t (withReducibleLeRfl_4 h l p hp t V v w s)
theorem maxGt (h : BsImpl a P) (k : BsImpl b Q) : BsImpl (max a b) fun p v => P p v ∧ Q p v :=
  fun p hp t V v w s => ⟨withReducibleLeRfl_4 h (le_max_left a b) p hp t V v w s, withReducibleLeRfl_4 k (le_max_right a b) p hp t V v w s⟩
theorem maxGtLeISup {P : ι → ∀ p, valuationSubringInProof p → Prop} (h : ∀ i, BsImpl b (P i)) : BsImpl b fun p v => ∀ i, P i p v := fun p hp t V v w s i => h i p hp t V v w s
theorem onePosMatrixGt (b : ℕ) : BsImpl b fun p v => InjInjectivePadicValNatData (existsSingle_2 b) v.V p := fun _ _ _ _ _ _ s => s
theorem factorialPosNotLeLt (N : ℕ) : Bp N fun p _ => N < p := impPrimeGt (coprimeGtCoprimeLt N)
theorem impPrimeFactorialPosLt (N : ℕ) : BsImpl N fun p _ => N < p := impPrimeGt_2 (coprimeGtCoprimeLt N)
theorem coprimeGtThreePosGt : Bp 3 fun p _ => p ≠ 3 := fun _ _ t _ _ _ => t.ne'
theorem coprimeGt (h : 0 < N) : Bp N fun p _ => N.Coprime p := impPrimeGt (coprimeGt_2 h)
theorem algebraicNumbersIsFractionRingGt (h : 0 < N) : BsImpl N fun p _ => ¬ p ∣ N := impPrimeGt_2 (notDvdOfPosOfLtForAllDataGt h)
theorem isFractionRingIsAlgebraicIffMem_2 (h : IsAlgebraicSubringCondition b c) : Bp b fun _ v => c ∈ v.V := impPrimeGt (isFractionRingIsAlgebraicIffMem h)
theorem valuationEqOne_43 (h : IsAlgebraicSubringCondition b c) (z : c ≠ 0) : BsImpl b fun _ v => v.V.valuation c = 1 := impPrimeGt_2 (valuationEqOne_50 h z)
theorem toSubringGt {l m : Type} {E : Matrix l m ℂ} (h : ∀ i j, IsAlgebraicSubringCondition b (E i j)) : Bp b fun _ v => FrobeniusCongruences.addSubgroupLam.ColDetAbsoluteValueColData v.V.toSubring E :=
  ofFiniteProdPosGt fun i => ofFiniteProdPosGt fun j => isFractionRingIsAlgebraicIffMem_2 (h i j)
theorem powGt_6 (g : submoduleCompletion F) (R n : ℕ) (h : 0 < N) (x : n ≤ R := by omega) (y : N ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    BsImpl (F R) fun p _ => ∀ j, N ^ j ∈ ActValidCondition n p :=
  impValuationSubring (impPrimeGt_2 (primeFactorsCardMem g R n h)) fun _ _ _ k j => ⟨pow_pos h j, fun l t d => k.2 l t (t.dvd_of_dvd_pow d)⟩
theorem ContainsSpecialLinearExistsSingle.ex (fkImpl : ContainsSpecialLinearExistsSingle F) (h : BsImpl a P) (R : ℕ) (l : a ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    ∃ (r : ℕ) (w : valuationSubringInProof r), r.Prime ∧ R < r ∧ r ≤ F R ∧ P r w :=
  let ⟨r, w, hr, x, y, s⟩ := (fkImpl R B).2; ⟨r, w, hr, x, y, withReducibleLeRfl_4 h l r hr x w.V w.lt w.lt s⟩
theorem ContainsSpecialLinearExistsSingle.rangeIdentity_2 (fkImpl : ContainsSpecialLinearExistsSingle F) (R : ℕ) (B : 65536 ≤ R := by omega) :
    Bp (F R) fun p v => ∀ σ, IsAlgebraicCoeffCondition v.V 1 σ ∨ (InjInjectivePadicValNatData (existsSingle_2 R) v.V p ∧ IsAlgebraicCoeffCondition v.V p σ) → ∀ a ∈ existsSingle_2 R, σ a = a := impMulPos (fkImpl R B).1 fun _ _ _ k => k.2
theorem ContainsSpecialLinearExistsSingle.algebraMapEqSingle (fkImpl : ContainsSpecialLinearExistsSingle F) (R : ℕ) (B : 65536 ≤ R := by omega) : BsImpl (max R (F R)) fun _ v => ∀ c ∈ existsSingle_2 R, c ∈ v.V → c ∈ FrobeniusCongruences.addSubgroupLam.subringInProof_27 v :=
  impValuationSubring (maxGt (onePosMatrixGt R) (primeImp (fkImpl R B).1)) fun p v hp k c h i =>
    let ⟨z, e⟩ := IntegralAffineCharts.aLeCard.valuationLtOne_31 hp v.lt i (k.1 c h i)
    ⟨z, _, k.2.1 _ (sub_mem h (intCast_mem _ z)) e, by rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hp.ne_zero), add_sub_cancel]⟩
theorem ContainsSpecialLinearExistsSingle.subringGt_5 (fkImpl : ContainsSpecialLinearExistsSingle F) (h : IsAlgebraicSubringCondition R c) (B : 65536 ≤ R := by omega) : BsImpl (max R (F R)) fun _ v => c ∈ FrobeniusCongruences.addSubgroupLam.subringInProof_27 v :=
  impValuationSubring (maxGt (fkImpl.algebraMapEqSingle R) (primeImp (isFractionRingIsAlgebraicIffMem_2 h))) fun _ _ _ k => k.1 c (withReducibleLeRfl h) k.2
theorem matrixEqMul_14 (al : PrimeValuationSubringCondition_2 F S) {D : Dt} {C : D.BaseBaseIsAlgebraicYData} (e : C = S.C D) (s : mvPowerSeries_3 D R) :
    Bp (F R) fun _ v => ∀ d α y, DenEqvCondition D D d α → MvPolynomialIsHomogeneousCondition_4 v C y → MvPolynomialIsHomogeneousCondition_4 v C (algebraicIndependentEqZero α y) := e ▸ impMulPos (al D D R s s) fun _ _ _ k => k.2.1
end

variable {D D' : Dt} {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {o : SubgroupMatRangeMatData T D} {C : D.BaseBaseIsAlgebraicYData} {M r : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} {𝔱 : CoeffConstantZeroCondition D.n} {x : T.X} {f : T.R}
theorem withReducibleLeRfl_6 {n} {L : LieLattice n} (h : MatrixDerivationCondition L R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : MatrixDerivationCondition L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem subringMonoMatrix {K α : Type} [Field K] [LstSubgroupCondition K α] {z : α} (h : MvPolynomialMatrixCondition K R z) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : MvPolynomialMatrixCondition K R' z := fun j => subringMono (h j) l
theorem powBoundInProof_34 {σ τ : Type} {α : Matrix σ τ ℚ} (h : subalgebraInProof_3 R α) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : subalgebraInProof_3 R' α := fun i j => subringMono (h i j) l
theorem castLeMatrix (h : mvPowerSeries_3 D R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : mvPowerSeries_3 D R' := ⟨h.1.trans l, withReducibleLeRfl_6 h.2.1 l, subringMonoMatrix h.2.2 l⟩
theorem subringToVal (h : subringInProof M R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : subringInProof M R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem subringInProof_30 (h : 65536 ≤ R := by omega) : subringInProof 3 R := ⟨three_pos, dvd_rfl, by omega⟩
theorem withReducibleLeRfl_7 {n} {U : CoeffConstantZeroCondition n} (h : AdelicGaloisAction.SubmoduleSpanCondition U R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : AdelicGaloisAction.SubmoduleSpanCondition U R' :=
  h.trans (Submodule.span_mono fun _ ⟨u, z, e, k⟩ => ⟨u, z, e, fun i => (k i).trans (Int.ofNat_le.2 l)⟩)
theorem KerIsOfFinAddOrderRangeKerData.up (h : KerIsOfFinAddOrderRangeKerData D y 𝔱 R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : KerIsOfFinAddOrderRangeKerData D y 𝔱 R' := ⟨castLeMatrix h.1 l, h.2.1, subringMonoMatrix h.2.2.1 l, withReducibleLeRfl_7 h.2.2.2 l⟩
theorem ValuationSubringOverCondition.up {ρ : IntegralExpansions.SubmoduleMatrixCondition D 𝔱} (h : ValuationSubringOverCondition ρ R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : ValuationSubringOverCondition ρ R' :=
  ⟨h.1, withReducibleLeRfl_7 h.2.1 l, fun i => subringMonoMatrix (h.2.2.1 i) l, powBoundInProof_34 h.2.2.2 l⟩
theorem ValuationSubringOverCondition.factorialBoundIdentity {ρ : IntegralExpansions.SubmoduleMatrixCondition D 𝔱} (h : ValuationSubringOverCondition ρ R) (s : mvPowerSeries_3 D R) : KerIsOfFinAddOrderRangeKerData D D.y₀ 𝔱 R := ⟨s, h.1.1, s.2.2, h.2.1⟩
theorem submoduleAddSubmonoid.up (h : submoduleAddSubmonoid m R f) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : submoduleAddSubmonoid m R' f := h.imp fun _ k => ⟨matrixInProof_46 k.1 l, k.2⟩
theorem SubringMonoCondition.up (h : SubringMonoCondition m R f) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : SubringMonoCondition m R' f := h.imp fun _ k => ⟨k.1, k.2.1.trans l, fun i => (k.2.2.1 i).up l, k.2.2.2⟩
theorem modelInProof_2.up (h : modelInProof_2 m R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : modelInProof_2 m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, PureShimuraBounds.K.P.eqvAddSubmonoid h.2.2.2.2.2 l⟩
theorem ModelElimCondition.up (h : ModelElimCondition m R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : ModelElimCondition m R' := ⟨h.1.up l, fun I => (h.2 I).up l⟩
theorem elimInProof_4.up (h : elimInProof_4 m R x) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : elimInProof_4 m R' x := subringMonoMatrix h l
theorem subgroupInProof_8.up {m' : T.AlgebraicNumbersMatrixIntermediate} {γ} (h : subgroupInProof_8 m R m' γ) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : subgroupInProof_8 m R' m' γ := fun j => (h j).up l
theorem Ls.up {T₀ : subgroupInProof} {m₀ : T₀.AlgebraicNumbersMatrixIntermediate} {L} (h : Ls m R m₀ L) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : Ls m R' m₀ L := ⟨h.1.trans l, fun a i => (h.2 a i).up l⟩
theorem subalgebraInProof.up {α} {C : D'.BaseBaseIsAlgebraicYData} (h : subalgebraInProof R o α C M m) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : subalgebraInProof R' o α C M m :=
  ⟨⟨castLeMatrix h.sz.1 l, castLeMatrix h.sz.2.1 l, subringToVal h.sz.2.2.1 l, h.sz.2.2.2.1.up l, h.sz.2.2.2.2⟩, h.is,
    fun σ y y' u k => h.dimEqDim σ y y' u fun z t => k z (withReducibleLeRfl_2 l t)⟩
theorem Z.up (h : Z S R o C M m) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : Z S R' o C M m := ⟨h.tosubalgebraInProof.up l, h.eq⟩
theorem Z.sd (h : Z S R o C M m) : mvPowerSeries_3 D R := h.sz.1
theorem Z.mvPolynomialInProof_3 (h : Z S R o C M m) : subringInProof M R := h.sz.2.2.1
theorem Z.mvPolynomialIdentity_20 (h : Z S R o C M m) : ModelElimCondition m R := h.sz.2.2.2.1
theorem Z.withLpEqStar (h : Z S R o C M m) : subalgebraInProof R o 1 (S.C D) M m := h.eq ▸ h.tosubalgebraInProof
theorem Z.toLexIdentity (h : Z S R o C M m) : 0 < M ∧ 3 ∣ M ∧ Is o 1 C M m ∧ M ≤ R ∧ D.n ≤ R := ⟨h.mvPolynomialInProof_3.1, h.mvPolynomialInProof_3.2.1, h.is, h.mvPolynomialInProof_3.2.2, h.sd.2.1.1⟩
theorem valuationSubringInProof_8.up (h : valuationSubringInProof_8 R C y 𝔱) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : valuationSubringInProof_8 R' C y 𝔱 := ⟨⟨aevalEqAlgebraMap_14 h.1.1 l, withReducibleLeRfl_4 h.1.2 l⟩, withReducibleLeRfl_4 h.2 l⟩
theorem MatrixSubmoduleCondition.up (h : MatrixSubmoduleCondition R y o m M r) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : MatrixSubmoduleCondition R' y o m M r := withReducibleLeRfl_4 h l
theorem elimInProof_4.coeffGt (h : elimInProof_4 m R x) (i : m.κ) : IsAlgebraicSubringCondition R (T.ev x (m.z i)) := h (i, ())
theorem elimInProof_4.subringLinearMap (h : ∀ i, IsAlgebraicSubringCondition R (T.ev x (m.z i))) : elimInProof_4 m R x := fun j => h j.1
theorem elimInProof_4.totalDegreeEqAeval (h : elimInProof_4 m R x) : m.RationalPointInProof AlgebraicNumbersImpl x := fun i => zMemAlgebraicNumbers (h.coeffGt i)
theorem elimInProof_4.cardFactorial (h : elimInProof_4 m R x) (l : R ≤ b := by first | with_reducible exact le_rfl | omega) : m.RationalPointInProof (existsSingle_2 b) x := fun i => withReducibleLeRfl (h.coeffGt i) l
theorem elimInProof_4.mvPolynomialEqAeval (h : elimInProof_4 m R x) : Ab R fun _ V => m.Pt V x := by
  obtain ⟨c, hc, n⟩ := ((m.pts _).1 ⟨x, rfl⟩).1
  refine fun p hp t V v => ⟨fun i => isFractionRingIsAlgebraicIffMem (h.coeffGt i) p hp t V v, c, hc, ?_⟩
  simp only [AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero, Finsupp.prod, map_prod, map_pow]
  exact Finset.prod_eq_one fun i q => by rw [valuationEqOne_50 (h.coeffGt i) (n i q) p hp t V v, one_pow]
theorem SubgroupMvPolynomialCondition.mapDomainEqDegree (detMatrix : SubgroupMvPolynomialCondition F S) (e : C = S.C D) (s : mvPowerSeries_3 D R) (l : subringInProof M R) : ∃ (T : subgroupInProof) (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate), Z S (F R) o C M m :=
  let ⟨T, o, m, z, _⟩ := detMatrix D M R s l; ⟨T, o, m, e ▸ z⟩
theorem SubringExistsSingleCondition.at (traceEqZero : SubringExistsSingleCondition F S) (e : C = S.C D) (s : mvPowerSeries_3 D R) (l : subringInProof M R) (cm : D.FiniteDimensionalStarCondition y) (k : MvPolynomialMatrixCondition ℝ R y) (σ : ℂ ≃+* ℂ)
    (h : ∀ a ∈ existsSingle_2 (F R), σ a = a) : σ (C.ζ 3) = C.ζ 3 ∧ (∃ u, C.SrcTgtCoreConditionToRData σ y y u) ∧ ∀ u, C.SrcTgtCoreConditionToRData σ y y u → expSym M (u M) 1 :=
  e ▸ traceEqZero D y M R s l cm k σ h
theorem factorialEqOne_2 {q : ℚ} (h : IsAlgebraicSubringCondition R q) : ((R.factorial : ℚ) * q).den = 1 := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial q.den_pos ((PureShimuraBounds.K.ForAllDataInProof.denIsIntegral R _ (pNeNatDegree_3 h)).2.2.2.2.2.2 q rfl).1
  rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
theorem factorialInProof_2 (g : submoduleCompletion F) {α d} (s : mvPowerSeries_3 D R) (q : subalgebraInProof_3 R α) (h : DenEqvCondition D D d α) : DenEqvCondition D D (F R).factorial α :=
  ⟨Nat.factorial_pos _, h.2.1, h.2.2.imp fun β k => ⟨k.1, k.2.1, k.2.2.1, fun i j => ⟨factorialEqOne_2 (subringMono (q i j) (g.auxTerm R)),
    factorialEqOne_2 (g.instInvMatrix q k.2.1 ((Fintype.card_fin _).trans_le s.2.1.1) s.1 j i)⟩⟩⟩

end PureShimuraBounds.M
