import P.IntegralShimuraModels.AutomorphicGradedModel.DynamicalSetting
import P.PadicFrobeniusMethod.WeightSupportedMatrices.CoprimeInvEqRightInv
import P.IntegralShimuraModels.AutomorphicGradedModel.MatrixEqCard
import P.PureShimuraVarieties.HermitianSymmetricDomains.OneSymmTransSelf
import P.PureShimuraVarieties.GaloisActionOnPoints.TransitionMap2

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius.Lx
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial isAlgebraicIff idealEqFinrank algebraicIndependentEqZero mvPolynomialInProof_3 ActValidCondition)
open AdelicGaloisAction (expSymIffCastRingHom expSym_3 isSymmInProof expSym_2 expSym_5 expSym_4 linExpSym matrixEqZero_4)
open AdelicGaloisAction.CountGeneralPositionCondition (mulDivMulLeftMulNeZeroIffLeftEq)
open PadicFrobenius.K (addIff_2 mulEqOne_3 mulEqOne_2 addIff subMembershipIff subMembershipLePow mulIdentity_362)
variable {D : Dt} {n d M N Q p j : ℕ} {α β β' : FlipCondition D.n ℚ} {γ δ : memPts D.n} {y y' : MatrixMvPolynomialCondition D.n ℝ} {V : ValuationSubring ℂ} {v : valuationSubringInProof p}

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem impOnePos (h : PrimeValuationSubringCondition P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : PrimeValuationSubringCondition Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem onePosMulPos (k : ∀ p V, P p V) : PrimeValuationSubringCondition P := ⟨1, one_pos, fun p _ _ V _ => k p V⟩
theorem maxGt_3 (h : PrimeValuationSubringCondition P) (k : PrimeValuationSubringCondition Q) : PrimeValuationSubringCondition fun p V => P p V ∧ Q p V :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l => ⟨b p i (mt (·.mul_right N) j) V l, d p i (mt (·.mul_left M) j) V l⟩⟩
theorem haveIOfFiniteGt {ι : Type} [Finite ι] {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, PrimeValuationSubringCondition (P i)) : PrimeValuationSubringCondition fun p V => ∀ i, P i p V := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l⟩
end
theorem mvPolynomialIdentity (l : V.valuation p < 1) (c : d.Coprime p) : V.valuation d = 1 := by
  refine ((V.valuation_le_one_iff _).2 (natCast_mem V d)).eq_of_not_lt fun k => ?_
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 c
  have i : ∀ (a : ℤ) (x : ℂ), V.valuation x < 1 → V.valuation (a * x) < 1 := fun a x h => by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (intCast_mem V a))).trans_lt h
  have := V.valuation.map_add_lt (i a _ k) (i b _ l)
  rw [show (a * d + b * p : ℂ) = 1 by exact_mod_cast e, map_one] at this
  exact lt_irrefl _ this
theorem coeffMemE {u x : ℂ} (h : V.valuation u = 1) (a : u * x ∈ V) : x ∈ V := by
  rwa [← V.valuation_le_one_iff, map_mul, h, one_mul, V.valuation_le_one_iff] at a
theorem coprimeGt_2 (h : 0 < d) : PrimeValuationSubringCondition fun p _ => d.Coprime p := ⟨d, h, fun _ a b _ _ => (a.coprime_iff_not_dvd.2 b).symm⟩
theorem isFractionRingIsAlgebraicIffMem {c : ℂ} (h : IsAlgebraic ℚ c) : PrimeValuationSubringCondition fun _ V => c ∈ V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine impOnePos (coprimeGt_2 (Int.natAbs_pos.2 d0)) fun p V _ l a => coeffMemE (mvPolynomialIdentity l a) ?_
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((i.smul d.sign).tower_top (A := V))
  rw [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, Int.cast_natCast] at e
  exact e ▸ w.2
theorem zModEqOne (h : γ ∈ D.subMembership M) : expSym M γ.1 1 := (subMembershipIff.1 h).2
theorem subMembershipMembership_2 (h : γ ∈ D.subMembership N) (c : expSym M γ.1 1) : γ ∈ D.subMembership M := subMembershipIff.2 ⟨(subMembershipIff.1 h).1, c⟩
theorem expSym_14 {n : ℕ} {A : FlipCondition n ℤ} (c : expSym M A 1) (e : ℕ) : expSym M (A ^ e) 1 := by
  induction e with
  | zero => rw [pow_zero]; exact expSym_3
  | succ e a => simpa [pow_succ] using expSym_5 a c
theorem subringCard_2 {n : ℕ} (a : M ∈ ActValidCondition n p) (b : N ∈ ActValidCondition n p) : M * N ∈ ActValidCondition n p :=
  ⟨Nat.mul_pos a.1 b.1, fun l h d => (h.dvd_mul.1 d).elim (a.2 l h) (b.2 l h)⟩
theorem powMembership_2 {n : ℕ} (a : M ∈ ActValidCondition n p) (j : ℕ) : M ^ j ∈ ActValidCondition n p := ⟨pow_pos a.1 j, fun l h d => a.2 l h (h.dvd_of_dvd_pow d)⟩
theorem primeFactorsCardMem (n : ℕ) (h : 0 < Q) : PrimeValuationSubringCondition fun p _ => Q ∈ ActValidCondition n p :=
  ⟨∏ l ∈ Q.primeFactors, l * Nat.card (GL (Fin n) (ZMod l)), Finset.prod_pos fun l m =>
    haveI := Fact.mk (Nat.prime_of_mem_primeFactors m); Nat.mul_pos (NeZero.pos l) Nat.card_pos,
    fun _ _ k _ _ => ⟨h, fun l a b c => k (c.trans (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨a, b, h.ne'⟩)))⟩⟩
theorem valuationIdentity {n : ℕ} (hp : p.Prime) (a : M ∈ ActValidCondition n p) {A B : FlipCondition n ℤ} (c : expSym M (A * B) 1) : ∃ e, ¬ p ∣ e ∧ expSym M (A ^ e) 1 := by
  induction M using induction_on_primes with
  | zero => exact absurd a.1 (lt_irrefl 0)
  | one => exact ⟨1, hp.not_dvd_one, fun _ _ => one_dvd _⟩
  | prime_mul l M lp ih =>
    obtain ⟨e, e1, e2⟩ := ih ⟨Nat.pos_of_mul_pos_left a.1, fun q h d => a.2 q h (d.mul_left l)⟩ (expSym_4 (Dvd.intro_left _ rfl) c)
    have c' := expSymIffCastRingHom.1 (expSym_4 (Dvd.intro _ rfl) c)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at c'
    have e3Impl : expSym l (A ^ Nat.card (GL (Fin n) (ZMod l))) 1 := expSymIffCastRingHom.2 ((map_pow (Int.castRingHom (ZMod l)).mapMatrix A _).trans
      ((congrArg Units.val (pow_card_eq_one' (x := Units.mkOfMulEqOne _ _ c'))).trans (map_one (Int.castRingHom (ZMod l)).mapMatrix).symm))
    by_cases q : l ∣ M
    · refine ⟨e * l, fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_right _), fun i j => ?_⟩
      rw [pow_mul, ← mul_geom_sum, mul_comm l, Nat.cast_mul, mul_apply]
      refine Finset.dvd_sum fun k _ => mul_dvd_mul (e2 i k) ?_
      simpa [Matrix.sum_apply] using dvd_add (Finset.dvd_sum fun t (_ : t ∈ Finset.range l) => expSym_14 (expSym_4 q e2) t k j)
        (dvd_mul_right (l : ℤ) ((1 : FlipCondition n ℤ) k j))
    · refine ⟨e * Nat.card (GL (Fin n) (ZMod l)), fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_left _),
        fun i j => ?_⟩
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.2 (lp.coprime_iff_not_dvd.2 q)).mul_dvd (by rw [pow_mul']; exact expSym_14 e3Impl e i j)
        (by rw [pow_mul]; exact expSym_14 e2 _ i j)
section
variable {C : D.BaseBaseIsAlgebraicYData} {σ : ℂ ≃+* ℂ} {u u' : ℕ → FlipCondition D.n ℤ}
theorem arithmeticActionGtMul (m : C.SrcTgtCoreConditionToRData σ y y' u) (h : γ ∈ D.subMembership 3) : C.SrcTgtCoreConditionToRData σ y (arithmeticAction γ y') fun N => γ.1 * u N := ((matrixEqZero_4 D (linExpSym C) σ y y' u m).2.2.1 γ h).1
theorem existsSubMembershipY {z : MatrixMvPolynomialCondition D.n ℝ} (m : C.SrcTgtCoreConditionToRData σ y y' u) (m' : C.SrcTgtCoreConditionToRData σ y z u') :
    ∃ β ∈ D.subMembership 3, z = arithmeticAction β y' ∧ ∀ N, 0 < N → expSym N (u' N) (β.1 * u N) := by
  simpa using (matrixEqZero_4 D (linExpSym C) σ y y' u m).2.1 1 (one_mem _) z u' ((TorCondition.arithmeticActionEqEval y).symm ▸ m')
theorem mapDivExpSymEq (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (m : C.SrcTgtCoreConditionToRData σ y y' u) (c : expSym M (u M) 1) (i j) :
    σ (C.θ M y i / C.θ M y j) = C.θ M y' i / C.θ M y' j :=
  (map_div₀ σ _ _).trans (mulDivMulLeftMulNeZeroIffLeftEq ((C.ex M σ p d z).2 _ _ _ m c).2.2 i j).symm
theorem existsExpSym_2 (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (h : y ∈ D.X)
    (f : ∀ i j, σ (C.θ M y i / C.θ M y j) = C.θ M y i / C.θ M y j) : ∃ u, C.SrcTgtCoreConditionToRData σ y y u ∧ expSym M (u M) 1 := by
  obtain ⟨y', u, m, c⟩ := (C.ex M σ p d z).1 y h
  have h' := (C.wf _ _ _ _ m).2.1
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C.base M p d).1.model.ne y h)
  have e := fun i => (f i j).symm.trans (mapDivExpSymEq p d z m c i j)
  have n' : C.θ M y' j ≠ 0 := fun q => by simpa [q, show C.θ M y j ≠ 0 from n] using e j
  obtain ⟨γ, a, b⟩ := ((C.base M p d).1.sep y' h' y h).1 ⟨_, div_ne_zero n n', funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← e, div_mul_cancel₀ _ n]⟩
  exact ⟨_, by simpa only [← b] using arithmeticActionGtMul m (subMembershipLePow d a), by simpa using expSym_5 (zModEqOne a) c⟩
end
theorem subEqMul (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (lieClosure : F.LieClosureCondition) (mkHu : F.CardMvPolynomialCondition) (c2 : F.C2Impl) : SubringExistsSingleCondition := fun D C c M cm p d => by
  let S : Set ℂ := {C.ζ 3, C.ζ M} ∪ .range fun q : _ × _ => C.θ M c q.1 / C.θ M c q.2
  have := ((Set.toFinite _).union (Set.finite_range _) : S.Finite).to_subtype
  refine ⟨.adjoin ℚ S, IntermediateField.finiteDimensional_adjoin ?_, fun σ h => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨q, rfl⟩)
    exacts [(C.base 3 three_pos dvd_rfl).2.isIntegral, (C.base M p d).2.isIntegral,
      (mem_algebraicClosure_iff.1 (AdelicGaloisAction.ShimuraDatumOperations.existsSubfieldClosure auImpl lieClosure mkHu C p d cm _ _)).isIntegral]
  replace h := fun a m => h a (IntermediateField.subset_adjoin ℚ S m)
  obtain ⟨u, m, k⟩ := existsExpSym_2 p d (h _ (.inl (.inr rfl))) cm.1 fun i j => h _ (.inr ⟨(i, j), rfl⟩)
  refine ⟨h _ (.inl (.inl rfl)), ⟨u, m⟩, fun u' m' => expSym_2 ?_ k⟩
  obtain ⟨β, a, b, e⟩ := existsSubMembershipY m m'
  simpa [GaloisActionOnPoints.IsPreconnectedConnectedComponentInTheory.vEqAlgebraicIndependent c2 a cm.1 b.symm] using e M p

def Dv (V : ValuationSubring ℂ) (r : ℂ) : AddSubgroup ℂ where
  carrier := {z | ∃ w ∈ V, z = r * w}
  add_mem' := by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨_, add_mem h k, (mul_add _ _ _).symm⟩
  zero_mem' := ⟨0, zero_mem _, (mul_zero _).symm⟩
  neg_mem' := by rintro _ ⟨a, h, rfl⟩; exact ⟨_, neg_mem h, (mul_neg _ _).symm⟩
abbrev subringMonomial : FlipCondition n ℚ →+* FlipCondition n ℂ := (Rat.castHom ℂ).mapMatrix
abbrev torsionPoints_4 : FlipCondition n ℤ →+* FlipCondition n ℚ := (Int.castRingHom ℚ).mapMatrix
def existsIsUnitFactorial : memPts n →* FlipCondition n ℚ := (torsionPoints_4 (n := n)).toMonoidHom.comp (Units.coeHom _)
section
variable {r a z : ℂ} {A : FlipCondition n ℂ} {x : MatrixMvPolynomialCondition n ℂ}
theorem mulEqEval (h : a ∈ V) (k : z ∈ Dv V r) : a * z ∈ Dv V r := let ⟨_, b, e⟩ := k; ⟨_, mul_mem h b, by rw [e, mul_left_comm]⟩
theorem sumMemUnivMem_2 (h : ∀ i k, A i k ∈ V) (k : ∀ i, x i ∈ Dv V r) (i) : (A *ᵥ x) i ∈ Dv V r :=
  sum_mem (t := .univ) fun j _ => mulEqEval (h i j) (k j)
theorem sumMemUnivMem (h : ∀ i k, A i k ∈ Dv V r) (k : ∀ i, x i ∈ V) (i) : (A *ᵥ x) i ∈ Dv V r :=
  sum_mem (t := .univ) (f := fun j => A i j * x j) fun j _ => mul_comm (x j) _ ▸ mulEqEval (k j) (h i j)
theorem vMembership_18 (h : ∀ i k, A i k ∈ V) (k : ∀ i, x i ∈ V) (i) : (A *ᵥ x) i ∈ V :=
  sum_mem (t := .univ) fun j _ => mul_mem (h i j) (k j)
theorem subringMonomialMemV (A : FlipCondition n ℤ) (i k) : subringMonomial (torsionPoints_4 A) i k ∈ V := by simp
theorem subringMonomialMembership {A B : FlipCondition n ℤ} (c : expSym N A B) (i k) : (subringMonomial (torsionPoints_4 A) - subringMonomial (torsionPoints_4 B)) i k ∈ Dv V N :=
  let ⟨w, e⟩ := c i k; ⟨w, intCast_mem V w, by simpa using congrArg (Int.cast : ℤ → ℂ) e⟩
theorem fderivIdentityMulNonsingInv_2 {G : Type} [Group G] (f : G →* FlipCondition n ℚ) (g : G) : f g⁻¹ = (f g)⁻¹ :=
  (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
theorem submoduleMatrixProjectiveVarieties (α : FlipCondition n ℚ) (x : MatrixMvPolynomialCondition n ℚ) : comapIdentity (isAdicCompleteIdeal (α *ᵥ x)) = subringMonomial α *ᵥ comapIdentity (isAdicCompleteIdeal x) := funext fun i => by simp [comapIdentity, isAdicCompleteIdeal, mulVec, dotProduct]
end
def CutOutInWeightContainsSpecial (D : Dt) (x : MatrixMvPolynomialCondition D.n ℂ) : Prop := ∀ y ∈ D.X, D.ofRealIdentity_2 y *ᵥ x = 0
def SubringMonomialSubMulVecCondition (V : ValuationSubring ℂ) (β : FlipCondition D.n ℚ) : Prop := ∀ x, (∀ i, x i ∈ V) → CutOutInWeightContainsSpecial D x → ∀ i, (subringMonomial β *ᵥ x) i ∈ V
variable {x : MatrixMvPolynomialCondition D.n ℂ}
theorem iffElimCondition : subalgebraMvPolynomial v D j α β ↔ ∀ x, (∀ i, x i ∈ v.V) → CutOutInWeightContainsSpecial D x → ∀ i, (subringMonomial α *ᵥ x - subringMonomial β *ᵥ x) i ∈ Dv v.V (p ^ j : ℕ) := by
  simp only [← sub_mulVec, ← map_sub, Nat.cast_pow]; rfl
theorem subringMonomialMemPow : subalgebraMvPolynomial v D j α 1 ↔ ∀ x, (∀ i, x i ∈ v.V) → CutOutInWeightContainsSpecial D x → ∀ i, (subringMonomial α *ᵥ x - x) i ∈ Dv v.V (p ^ j : ℕ) := by
  simp only [iffElimCondition, map_one, one_mulVec]
theorem torsionPoints_15 {A B : FlipCondition D.n ℤ} (c : expSym (p ^ j) A B) : subalgebraMvPolynomial v D j (torsionPoints_4 A) (torsionPoints_4 B) :=
  iffElimCondition.2 fun x a _ => sub_mulVec (subringMonomial (torsionPoints_4 A)) _ x ▸ sumMemUnivMem (subringMonomialMembership c) a
theorem ofRealHomInProof (h : L.MvPolynomialIsHomogeneousCondition D.L α) : L.MvPolynomialIsHomogeneousCondition D.L (subringMonomial α) := fun y => by
  have e : ∀ x, subringMonomial (ad D.L ℚ x) = ad D.L ℂ (comapIdentity (isAdicCompleteIdeal x)) := fun x => Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, comapIdentity, isAdicCompleteIdeal]
  rw [pi_eq_sum_univ' y, mulVec_sum, L.sumIdentity_2, L.sumIdentity_2, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg subringMonomial (h (Pi.single i 1))
  rw [map_mul, map_mul, e, e, submoduleMatrixProjectiveVarieties, show comapIdentity (isAdicCompleteIdeal (Pi.single i 1)) = Pi.single i 1 from funext fun k => by
    by_cases c : k = i <;> simp [comapIdentity, isAdicCompleteIdeal, c]] at this
  rw [mulVec_smul, L.matrixMapSmulEq, L.matrixMapSmulEq, mul_smul_comm, smul_mul_assoc, this]
theorem xMemAdd (h : α * β = 1) (x : MatrixMvPolynomialCondition D.n ℂ) : subringMonomial α *ᵥ subringMonomial β *ᵥ x = x := by rw [mulVec_mulVec, ← map_mul, h, map_one, one_mulVec]
theorem subringMonomial_3 (h : DenEqvCondition D D d α) (c : CutOutInWeightContainsSpecial D x) : CutOutInWeightContainsSpecial D (subringMonomial α *ᵥ x) := fun y u => by
  have t : subringMonomial α⁻¹ *ᵥ comapIdentity y = comapIdentity (algebraicIndependentEqZero α⁻¹ y) := funext fun i => by simp [algebraicIndependentEqZero, comapIdentity, mulVec, dotProduct]
  rw [Dt.ofRealIdentity_2, ← xMemAdd (mulEqOne_3 h) (comapIdentity y), ← (ofRealHomInProof h.2.1.1).colIdentity, t]
  exact (congrArg _ (c _ ((addIff h).2.1.2 y u))).trans (mulVec_zero _)
theorem comapIdentityIffSubgroupZMod {a : MatrixMvPolynomialCondition D.n ℚ} : CutOutInWeightContainsSpecial D (comapIdentity (isAdicCompleteIdeal a)) ↔ ∀ y ∈ D.X, AdelicGaloisAction.HdImpl D y a := forall₂_congr fun y _ => by
  rw [Dt.ofRealIdentity_2, L.comapIdentityEqOfRealHom, ← L.comapIdentityEqOfReal, AdelicGaloisAction.HdImpl, funext_iff, funext_iff]; simp [comapIdentity]
theorem coprimeVMembership (h : γ ∈ D.subMembership M) : DenEqvCondition D D 1 (existsIsUnitFactorial γ) := PadicFrobenius.K.subMembershipAddIff h
theorem vMembershipAddIff (h : DenEqvCondition D D d α) (c : d.Coprime p) : SubringMonomialSubMulVecCondition v.V α := fun _ a _ => vMembership_18 (fun i k => coeffMemE (mvPolynomialIdentity v.lt c) (by
  obtain ⟨A, e⟩ := (addIff_2.1 h).2.2.2.2.1
  have := subringMonomialMemV (V := v.V) A i k
  rw [show torsionPoints_4 A = _ from e] at this
  simpa using this)) a
theorem univCard_3 (p0 : p ≠ 0) (h : DenEqvCondition D D d β) (k : SubringMonomialSubMulVecCondition v.V β) (k' : SubringMonomialSubMulVecCondition v.V β⁻¹) (a : DenEqvCondition D D N α) (o : subalgebraMvPolynomial v D j α 1) :
    subalgebraMvPolynomial v D j (β⁻¹ * α * β) 1 := subringMonomialMemPow.2 fun x m c i => by
  choose w hw e using subringMonomialMemPow.1 o _ (k x m c) (subringMonomial_3 h c)
  replace e : subringMonomial α *ᵥ subringMonomial β *ᵥ x - subringMonomial β *ᵥ x = ((p ^ j : ℕ) : ℂ) • w := funext e
  refine ⟨_, k' w hw (fun y u => (smul_eq_zero.1 ?_).resolve_left ((Nat.cast_ne_zero (R := ℂ)).2 (pow_ne_zero j p0))) i,
    congrFun (g := ((p ^ j : ℕ) : ℂ) • subringMonomial β⁻¹ *ᵥ w) ?_ i⟩
  · rw [← mulVec_smul, ← e, mulVec_sub, subringMonomial_3 a (subringMonomial_3 h c) y u, subringMonomial_3 h c y u, sub_zero]
  · rw [← mulVec_smul, ← e, mulVec_sub, xMemAdd (mulEqOne_2 h), map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec]
def subgroupMemPts (v : valuationSubringInProof p) (D : Dt) (M j : ℕ) : Subgroup (memPts D.n) where
  carrier := mvPolynomialInProof_3 v D M j
  mul_mem' {γ δ} a b := ⟨mul_mem a.1 b.1, subringMonomialMemPow.2 fun x m c i => by
    have := add_mem (sumMemUnivMem_2 (subringMonomialMemV γ.1) (subringMonomialMemPow.1 b.2 x m c) i) (subringMonomialMemPow.1 a.2 x m c i)
    rw [mulVec_sub, mulVec_mulVec, ← map_mul] at this
    exact (congrArg (· ∈ _) ((sub_add_sub_cancel _ _ _).trans (congrArg (fun t => (subringMonomial t *ᵥ x - x) i) (existsIsUnitFactorial.map_mul γ δ).symm))).mp this⟩
  one_mem' := ⟨one_mem _, (map_one torsionPoints_4) ▸ torsionPoints_15 expSym_3⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, subringMonomialMemPow.2 fun x m c i => by
    have := neg_mem (sumMemUnivMem_2 (subringMonomialMemV γ⁻¹.1) (subringMonomialMemPow.1 a.2 x m c) i)
    rwa [mulVec_sub, xMemAdd (α := torsionPoints_4 γ⁻¹.1) (β := isAlgebraicIff γ.1) (L.idealIdentityIdentity γ).2, Pi.sub_apply, neg_sub] at this⟩
theorem intCard (h : γ ∈ D.subMembership (M * p ^ j)) : γ ∈ mvPolynomialInProof_3 v D M j :=
  ⟨subMembershipLePow (Dvd.intro _ rfl) h, (map_one torsionPoints_4) ▸ torsionPoints_15 (expSym_4 (Dvd.intro_left _ rfl) (zModEqOne h))⟩
theorem mulIdentity_817 (p0 : p ≠ 0) (h : DenEqvCondition D D d α) (c : d.Coprime p) (u : δ ∈ mvPolynomialInProof_3 v D (M * d ^ 2) j) :
    ∃ γ ∈ mvPolynomialInProof_3 v D M j, α⁻¹ * existsIsUnitFactorial δ * α = existsIsUnitFactorial γ :=
  let ⟨γ, a, e⟩ := mulIdentity_362 h u.1
  ⟨γ, ⟨a, (show isAlgebraicIff γ.1 = α⁻¹ * existsIsUnitFactorial δ * α from e) ▸ univCard_3 p0 h (vMembershipAddIff h c) (vMembershipAddIff (addIff h) c) (coprimeVMembership u.1) u.2⟩, e.symm⟩

variable {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {C : D.BaseBaseIsAlgebraicYData} {g : T.G} {A : Subgroup T.G} {f : T.R}
def isPullbackSpec (o : SubgroupMatRangeMatData T D) (S : Subgroup (memPts D.n)) : Subgroup T.G where
  carrier := {g | ∃ γ ∈ S, o.mat g = existsIsUnitFactorial γ}
  mul_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, by rw [map_mul, map_mul, b, d]⟩
  one_mem' := ⟨1, one_mem _, by rw [map_one, map_one]⟩
  inv_mem' := fun ⟨_, a, b⟩ => ⟨_, inv_mem a, by rw [fderivIdentityMulNonsingInv_2, fderivIdentityMulNonsingInv_2, b]⟩
theorem gam (is : Is o 1 C M m) : g ∈ m.Γ ↔ ∃ γ ∈ D.subMembership M, o.mat g = existsIsUnitFactorial γ := by
  rw [is.subMembership g]; simp only [Matrix.one_mul, Matrix.mul_one]; rfl
theorem injectiveMemPts : Function.Injective (existsIsUnitFactorial : memPts n → _) := fun _ _ e => Units.ext (PadicFrobenius.K.injectiveInProof_5 e)
theorem matIdentity_4 (o : SubgroupMatRangeMatData T D) (h : γ ∈ D.subMembership M) : ∃ g, o.mat g = existsIsUnitFactorial γ := (o.inj.2 _).2 ⟨1, coprimeVMembership h⟩
theorem yEqX (l : SubalgebraCondition_5 v o M j A) (e : o.mat g = existsIsUnitFactorial γ) : g ∈ A ↔ γ ∈ mvPolynomialInProof_3 v D M j :=
  (l g).trans ⟨fun ⟨_, a, b⟩ => injectiveMemPts (e.symm.trans b) ▸ a, fun a => ⟨γ, a, e⟩⟩
theorem arithmeticActionIdentity_60 (e : o.mat g = existsIsUnitFactorial γ) (x : T.X) : o.pr (g • x) = arithmeticAction γ (o.pr x) := by rw [o.eqv, e]; exact PadicFrobenius.K.arithmeticActionMulIdentity γ _
theorem fMembership_2 (m : T.AlgebraicNumbersMatrixIntermediate) (i : m.κ) : m.z i ∈ T.aevalEqU m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem mulIdentity_26 (g g' : T.G) (f : T.R) : T.ρ (g * g') f = T.ρ g (T.ρ g' f) := by rw [map_mul]; rfl
theorem totalDegreeEqAeval_2 (op : A ∈ T.Op) (le : A ≤ m.Γ) (h : ∀ f ∈ T.aevalEqU A, T.ρ g f = f) (x : T.X) : ∃ a ∈ A, g • x = a • x :=
  m.sep A op le x _ fun f r => (congrArg (T.ev (g • x)) (h f r).symm).trans (T.algebraicNumbersIdentity g f x)
end PureShimura.HeckeFrobenius.Lx
