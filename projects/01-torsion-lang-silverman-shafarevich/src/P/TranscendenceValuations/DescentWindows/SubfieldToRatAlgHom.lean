import P.TranscendenceValuations.DescentWindows.RelativeInequalityAt
import P.TranscendenceValuations.DescentWindows.SMemEval
import P.TranscendenceValuations.DescentWindows.DisjSumEquivMapOfInjective
import P.TranscendenceValuations.DescentWindows.HcAnd
import P.TranscendenceValuations.ReductionModPrimes.IsAlgebraicFieldDual
set_option autoImplicit false

namespace SmallPointsDescent.ClosureLeRangeSubsetIffTheory
open MvPolynomial Set EffectiveElimination EffectiveElimination.B EffectiveElimination.B.Z SmallPointsDescent.M Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition Arithmetic.PolynomialElimination
open Arithmetic.V (PointImpl)
open Fintype (card)
theorem evalIdentity_22 (k : ℕ) : 2 ^ k ≤ T 1 k := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
attribute [local irreducible] EffectiveElimination.iteratedTower

theorem pullIdentity : CharZeroIsAlgClosedCondition_3 := fun ι K F _ _ _ _ _ _ g β b P t ⟨τ, κ, _, _, Y, c, toNNRealInProof_4, h⟩ => by
  obtain ⟨μ, R, -, n, r, k⟩ := EffectiveElimination.uNeFinrank ι τ κ F g g Y b c toNNRealInProof_4
  have x : ∀ {j}, Le j (T 0 g) g := .subInProof_2 (xBound_2 0 g)
  have l : arithmeticInProof_13 g g ≤ T 8 g := by
    unfold arithmeticInProof_13
    exact cMFieldProperties 8 0 (.pow (.add (.add x x) .ackBound) (.mul .ackBound (.pow (.add x .ackBound) .ackBound)))
  rw [h, h]
  exact k K β (fun o => n (t.1 μ o)) fun q m => t.2 q (boundedDegree_10 (r q m).1 l) (r q m).2

variable {K σ : Type} [Field K] {z : PointImpl K ℚ}
theorem polynomialMvPolynomial_3 (a : z.A) : z.val a = z.φ a := dif_pos a.2
theorem valueEqZero_36 : z.val 0 = 0 := (polynomialMvPolynomial_3 0).trans (map_zero _)
theorem nz {c : K} (m : c ∈ z.A) (m' : c⁻¹ ∈ z.A) (o : z.val c = 0) : c = 0 := by_contra fun n => by
  have := congrArg z.φ (Subtype.ext (mul_inv_cancel₀ n) : (⟨c, m⟩ : z.A) * ⟨_, m'⟩ = 1)
  rw [map_mul, (polynomialMvPolynomial_3 ⟨c, m⟩).symm.trans o, zero_mul, map_one] at this
  exact zero_ne_one this
theorem evalIdentity_38 {x : σ → K} {b : σ → ℚ} (v : ∀ i, x i ∈ z.A ∧ z.val (x i) = b i) (P : MvPolynomial σ ℤ) :
    aeval x P ∈ z.A ∧ z.val (aeval x P) = aeval b P := by
  let x' : σ → z.A := fun i => ⟨x i, (v i).1⟩
  have iterateAttributeLe : ((aeval x' P : z.A) : K) = aeval x P := polynomialIdentity_3 z.A.subtype x' P
  rw [← iterateAttributeLe, polynomialMvPolynomial_3, polynomialIdentity_3]
  exact ⟨(aeval x' P).2, congrArg (aeval · P) (funext fun i => (polynomialMvPolynomial_3 (x' i)).symm.trans (v i).2)⟩
theorem intermediateFieldGt (x : σ → K) : ∃ (Ω : Type) (_ : Field Ω) (φ : Ω →+* K) (β : σ → Ω), φ ∘ β = x ∧ Subfield.closure (range β) = ⊤ := by
  let β : σ → Subfield.closure (range x) := fun i => ⟨x i, Subfield.subset_closure ⟨i, rfl⟩⟩
  refine ⟨_, inferInstance, Subfield.subtype _, β, rfl, top_unique fun a _ => ?_⟩
  obtain ⟨a', m, e⟩ := Subfield.closure_le (t := (Subfield.closure (range β)).map (Subfield.subtype _)).2
    (range_subset_iff.2 fun i => ⟨β i, Subfield.subset_closure ⟨i, rfl⟩, rfl⟩) a.2
  exact Subtype.ext e ▸ m
variable [CharZero K] (lc : SubmonoidEtaleCoordinatesIsOpenData z)
include lc
theorem totalDegreeEqAeval (q : ℚ) : (q : K) ∈ z.A := by
  rw [Rat.cast_def, div_eq_mul_inv]
  exact mul_mem (intCast_mem _ _) (lc _ (natCast_mem _ _) (((polynomialMvPolynomial_3 (q.den : z.A)).trans (map_natCast _ _)).trans_ne (Nat.cast_ne_zero.2 q.den_ne_zero)))
def mulBoundInProof : Subalgebra ℚ K := ⟨z.A.toSubsemiring, totalDegreeEqAeval lc⟩
theorem fin {a : K} (m : a ∈ z.A) (h : IsAlgebraic ℚ a) : a = (z.val a : ℚ) := by
  have m' := sub_mem m (totalDegreeEqAeval lc (z.val a))
  refine sub_eq_zero.1 (nz m' ((mulBoundInProof lc).inv_mem_of_algebraic (x := ⟨_, m'⟩) (h.sub (isAlgebraic_algebraMap (z.val a)))) ?_)
  have e : ∀ q : ℚ, z.φ ⟨q, totalDegreeEqAeval lc q⟩ = q := fun q => eq_ratCast (z.φ.comp ((Rat.castHom K).codRestrict z.A (totalDegreeEqAeval lc))) q
  exact (polynomialMvPolynomial_3 ((⟨a, m⟩ : z.A) - (⟨_, totalDegreeEqAeval lc (z.val a)⟩ : z.A))).trans (by rw [map_sub, e, ← polynomialMvPolynomial_3, sub_self])
omit lc

theorem mvPolynomialEqT : CardAlgOfSizeCondition := by
  intro ι _ b S k G hk hG a e
  classical
  have traceEqMul_2 := xBound_2 2 k
  have traceEnd : 65536 ≤ T 2 k := containsSpecialLinear 2 k
  choose ρ hSpanLeGrpOver r d using fun i => LtRootMultiplicityIffIsRootIterateTheory.hcAnd ℚ S _ (b i) k (fun h => e (exceptionalInProof_2 h (cardLeMinpoly 10))) (a i)
  obtain ⟨K, _, _, x, z, lc, v, s, i⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (x : ι → K) (z : PointImpl K ℚ), SubmonoidEtaleCoordinatesIsOpenData z ∧
      (∀ i, x i ∈ z.A ∧ z.val (x i) = b i) ∧ (∀ i ∉ S, aeval (fun o : Option S => o.elim (x i) fun t : S => x t) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ fun t : S => x t := by
    obtain ⟨K, _, c, x, z, lc, v, s, i⟩ := Z.lift (π := Empty) (Sum.elim b Empty.elim) ρ r d
    exact ⟨K, _, c, x ∘ .inl, z, lc, fun i => v (.inl i), s, i.comp Sum.inl Sum.inl_injective⟩
  have A : ∀ i, AlgOfSize (T 2 k) (fun t : S => x t) (x i) := fun i => if m : i ∈ S then exceptionalInProof_2 (algOfSize_11 (fun t : S => x t) ⟨i, m⟩) (by omega) else
    ⟨ρ i, fun o => d i (by simp [o]), boundedDegree_10 (hSpanLeGrpOver i) (cMFieldProperties 1 1 (Le.mul (j := 0) (.subInProof_2 (evalIdentity_22 k)) (.subInProof_2 (xBound_2 1 k)))), s i m⟩
  have c : card S + card ι ≤ T 2 k := by
    have : card S ≤ card ι := Fintype.card_le_of_injective _ Subtype.val_injective
    omega
  have valuationLePow_2 := fun i => evalIdentity_38 (z := z) (x := fun o : Option S => o.elim (x i) fun t : S => x t) (b := fun o => o.elim (b i) fun t : S => b t)
    (by rintro (_ | t) <;> exact v _) (pderiv none (ρ i))
  have ty : ∀ R, Arithmetic.V.EffectiveForm.Bounded G R → aeval b R = 0 → aeval x R = 0 := fun R hAckBound h => by_contra fun n => n (nz (evalIdentity_38 v R).1
    (aMembership_2 lc v (ε := Subtype.val) ⟨i, c.trans hG, fun i => exceptionalInProof_2 (A i) hG⟩ (fun h => e (exceptionalInProof_2 h (unfoldContainsSpecialLinearLe (by omega) le_rfl)))
      ⟨1, R, b1Impl, hAckBound, n, by rw [map_one, mul_inv_cancel₀ n]⟩) ((evalIdentity_38 v R).2.trans h))
  obtain ⟨Ω, _, φ, β, rfl, top⟩ := intermediateFieldGt x
  have := φ.charZero
  have tr : ∀ i (P : MvPolynomial _ ℤ), φ (aeval (fun o : Option S => o.elim (β i) fun t : S => β t) P) =
      aeval (fun o : Option S => o.elim ((φ ∘ β) i) fun t : S => (φ ∘ β) t) P := fun i P => (polynomialIdentity_3 φ _ P).trans (by rw [elimIdentity_14]; rfl)
  have hAlgebraicIndependentEqOfComp : AlgebraicIndependent ℚ fun t : S => β t := .of_comp φ.toRatAlgHom i
  have hAlgOfSizeEqImp : ∀ i, AlgOfSize (T 2 k) (fun t : S => β t) (β i) := fun i => (A i).imp fun H h => ⟨h.1, h.2.1, (map_eq_zero φ).1 ((tr i H).trans h.2.2)⟩
  have al : ∀ a : Ω, IsAlgebraicSubringCondition (range fun t : S => β t) a := fun a => Subfield.closure_induction (p := fun a _ => IsAlgebraicSubringCondition (range fun t : S => β t) a)
    (by rintro _ ⟨i, rfl⟩; obtain ⟨H, o, -, h⟩ := hAlgOfSizeEqImp i; exact rangeInProof_17 h (lead hAlgebraicIndependentEqOfComp o)) isAlgebraic_one (fun _ _ _ _ => .add) (fun _ _ => .neg)
    (fun _ _ => .inv) (fun _ _ _ _ => .mul) (top.ge (Subfield.mem_top a))
  have tb : IsTranscendenceBasis ℚ fun t : S => β t :=
    ⟨hAlgebraicIndependentEqOfComp, fun s h => ((aEqZero_3.1 hAlgebraicIndependentEqOfComp).isTranscendenceBasis_iff_isAlgebraic.2 ⟨al⟩).2 s (aEqZero_3.1 h)⟩
  choose D hD using fun s : S => UniformBoundedness.ReductionModP.existsDerivation_11 tb (Pi.single s 1)
  refine ⟨Ω, inferInstance, this, β, top_unique fun a _ => Subfield.closure_le (t := (IntermediateField.adjoin ℚ (range β)).toSubfield).2
    (IntermediateField.subset_adjoin _ _) (top.ge (Subfield.mem_top a)), fun a h => ?_, ⟨hAlgebraicIndependentEqOfComp, c, hAlgOfSizeEqImp⟩, fun f h => ?_,
    fun R hAckBound h => (map_eq_zero φ).1 ((polynomialIdentity_3 φ β R).trans (ty R hAckBound h))⟩
  · have m : a ∈ (mulBoundInProof lc).comap φ.toRatAlgHom := sMemEval ρ top al D hD (fun i m => (map_eq_zero φ).1 ((tr i _).trans (s i m)))
      (fun i o => d i (by rw [← (valuationLePow_2 i).2, ← tr, o, map_zero, valueEqZero_36])) (fun i => (v i).1) (fun i => show φ _ ∈ z.A by
        rw [map_inv₀, tr]; exact lc _ (valuationLePow_2 i).1 ((valuationLePow_2 i).2.trans_ne (d i))) h
    exact IntermediateField.mem_bot.2 ⟨z.val (φ a), φ.injective ((map_ratCast φ _).trans (fin lc m (h.algHom φ.toRatAlgHom)).symm)⟩
  · rw [← (evalIdentity_38 v f).2, ← polynomialIdentity_3, h, map_zero, valueEqZero_36]

end SmallPointsDescent.ClosureLeRangeSubsetIffTheory
