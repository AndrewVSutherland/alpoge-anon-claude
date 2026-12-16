module

public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ArakelovDegree
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.ShiftAddBotMem
import P.GaloisGaussianGeometry.BaseGeometryExistence.HdiagDiagonal

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.EvalIdentityCastNeZeroCondition
open SubmoduleSystem SubmoduleSystem.Sub
variable (A : ArithmeticGaussianGeometry) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem comapSubmoduleEqBot_9 [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.toSubmoduleSystem.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ comap (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have h0 := (A.pl ℓ).T.bot_mem' ι
  have hK := (A.pl ℓ).T.inf_comap_mem_C (q • (1 : Matrix ι ι ℤ)) X hX ⊥ h0
  refine le_bot_iff.1 ((iffStrictSub (padicValInt ℓ q) hK h0).1 ?_)
  rw [← A.map_smul_eq_scale_padicValInt ℓ _ hK q hq, subEqBot_4]
  exact (monoIdentity _ inf_le_right).trans (comapSubmoduleLeB _ _)

theorem comapSubmoduleEqBot_6 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec)
    {X : (A.pl ℓ).T.toSubmoduleSystem.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ comap t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, hst⟩ := mulEqFactorial_2 ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (comapSubmoduleEqBot_9 A ℓ hq hX).le)
  rw [← hst, ← comapEqV]
  exact monotoneSetoid t bot_le

theorem relIdentity_60 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec)
    {X Y : (A.pl ℓ).T.toSubmoduleSystem.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.relIdentity_31 t (comapSubmoduleEqBot_6 A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))

variable [DecidableEq ι]
theorem injectiveMulVec_5 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := by
  intro v w h
  by_contra hvw
  refine hp (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v - w, sub_ne_zero.2 hvw, ?_⟩)
  rw [Matrix.mulVec_sub, h, sub_self]

theorem relIdentity_35 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.toSubmoduleSystem.Sub ι}
    (hY : Y ∈ (A.pl ℓ).T.C ι) (h : Y ≤ (A.pl ℓ).T.o.pow ι) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) +
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (monoIdentity p h) (arithmeticActionSumMemLe p _),
    relIdentity_60 A ℓ (injectiveMulVec_5 hp) (hSSIdentityMem _) hY]

theorem relEqPadicValInt_2 {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.map_smul_eq_scale_padicValInt ℓ _ (hSSIdentityMem _) q hq, relEqENNReal_22 _ (Nat.cast_nonneg _)]
  simp

theorem matrixIdentity_650 {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} (U : M.Sub Unit) (i : ι)
    (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).comap (matrixInProof_76 R fun _ => i) := by
  have hd : ∀ x : ι → M.W, arithmeticAction M.W (Matrix.diagonal (Function.update 1 i q)) x =
      fun k => Function.update (1 : ι → R) i q k • x k := fun x => funext fun k => by
    simp [arithmeticActionEqSum, Matrix.diagonal_apply, ite_smul]
  refine aEqB fun y => ⟨?_, fun ⟨hy, u, hu, e⟩ => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨arithmeticActionSumMemLe _ U ⟨x, hx, rfl⟩, fun _ => x i, aevalMemSubmodule_3.2 fun _ => aevalMemSubmodule_3.1 hx i, ?_⟩
    funext; simp [actIdentity, arithmeticActionIdentity_19, hd]
  · refine ⟨Function.update y i (u ()), aevalMemSubmodule_3.2 fun k => ?_, funext fun k => ?_⟩
    · by_cases hk : k = i
      · subst hk; simpa using aevalMemSubmodule_3.1 hu ()
      · simpa [hk] using aevalMemSubmodule_3.1 hy k
    · by_cases hk : k = i
      · subst hk; simpa [hd, actIdentity, arithmeticActionIdentity_19] using congrFun e ()
      · simp [hd, hk]

theorem relEqPadicValInt {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
      (padicValInt ℓ p.det : ℕ) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  let f (a : Matrix ι ι ℤ) := (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a)
  have split (a b : Matrix ι ι ℤ) (ha : a.det ≠ 0) : f (a * b) = f a + f b := by
    simp only [f]
    rw [← hIdentity, (A.pl ℓ).T.rel_add (monoIdentity a (arithmeticActionSumMemLe b _)) (arithmeticActionSumMemLe a _),
      relIdentity_60 A ℓ (injectiveMulVec_5 ha) (hSSIdentityMem _)
        ((A.pl ℓ).T.map_mem_C b _ (hSSIdentityMem _))]
  refine hdiagDiagonal (fun a => f a = (padicValInt ℓ a.det : ℕ)) ?_ (fun i q hq => ?_)
    (fun i j c hij => ?_) (fun a b ha hb singleIdentity evalIdentity => ?_) (fun c a hc ha polynomialEqMvPolynomial singleIdentityEvalIdentity_2 => ?_) hp
  · simp [f, (A.pl ℓ).T.rel_eq_zero_of_le]
  · simp only [f]
    rw [matrixIdentity_650, (A.pl ℓ).T.rel_inf, ← (A.pl ℓ).T.relIdentity_6,
      Sub.powEqObj (matrixEqOne_21 fun _ _ _ => Subsingleton.elim _ _), relEqPadicValInt_2 A ℓ hq]
    simp [Matrix.det_diagonal, Finset.prod_update_of_mem]
  · have e : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      simp [Matrix.transvection_mul_transvection_same, hij]
    simp [f, Sub.powEqObj e, (A.pl ℓ).T.rel_eq_zero_of_le, Matrix.det_transvection_of_ne i j hij]
  · rw [split a b ha, singleIdentity, evalIdentity, Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have h1 : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]; exact pow_ne_zero _ hc
    rw [← Matrix.one_mul a, ← Matrix.smul_mul, split _ _ h1, polynomialEqMvPolynomial, Matrix.det_mul,
      padicValInt.mul h1 ha, Nat.cast_add] at singleIdentityEvalIdentity_2
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 singleIdentityEvalIdentity_2

end ArithmeticProofFramework.EvalIdentityCastNeZeroCondition
