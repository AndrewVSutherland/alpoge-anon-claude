module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition7
public import P.DiophantineApplications.CurveDerivativeSizes.Derivation

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Arithmetic.V

namespace NumberFieldCardCarrierCondition_14

section Point
variable {L F : Type} [Field L] [Field F] (z : PointImpl L F)

private theorem pointEq {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [PointImpl.val, h]

private theorem valueEqZero_2 : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem]
  exact map_zero z.φ

private theorem algebraMapInProof_2 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [pointEq z (z.A.mul_mem ha hb), pointEq z ha, pointEq z hb, ← map_mul]
  rfl

private theorem valuationBound_11 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  rw [pointEq z (z.A.sub_mem ha hb), pointEq z ha, pointEq z hb, ← map_sub]
  rfl

private theorem prodIdentity_4 {ι : Type} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, pointEq z z.A.one_mem]
    exact map_one z.φ
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      algebraMapInProof_2 z (h i (Finset.mem_insert_self i s))
        (z.A.prod_mem fun k hk => h k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => h k (Finset.mem_insert_of_mem hk)]

private theorem coeffIdentity_86 {A : Type} (H : MvPolynomial A L) (β : A →₀ ℕ) :
    (onePointZMod_6 z H).coeff β = z.val (H.coeff β) := by
  classical
  rw [onePointZMod_6, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, valueEqZero_2]

private theorem mvPolynomialIdentity_358 {A : Type} (p : MvPolynomial A z.A) :
    onePointZMod_6 z (MvPolynomial.map z.A.subtype p) = MvPolynomial.map z.φ p := by
  ext β
  rw [coeffIdentity_86, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  exact pointEq z (p.coeff β).2

end Point

private theorem matrixDetIdentity_13 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : ℕ → R)
    (D : ℕ) :
    f (matrixDet_7 a D) = matrixDet_7 (fun m => f (a m)) D := by
  rw [matrixDet_7, matrixDet_7, RingHom.map_det]
  congr 1

private theorem subtypeRange_2 {L F E A : Type} [Field L] [Field F] [Field E] [Algebra F E]
    (z : PointImpl L F) (v : A → E) (a : ℕ → MvPolynomial A L)
    (ha : ∀ m, a m ∈ (MvPolynomial.map (σ := A) z.A.subtype).range) (D : ℕ) :
    MvPolynomial.aeval v (onePointZMod_6 z (matrixDet_7 a D)) =
      matrixDet_7 (fun m => MvPolynomial.aeval v (onePointZMod_6 z (a m))) D := by
  choose a' ha' using fun m => RingHom.mem_range.1 (ha m)
  have h1 : matrixDet_7 a D = MvPolynomial.map z.A.subtype (matrixDet_7 a' D) := by
    rw [matrixDetIdentity_13]
    simp only [ha']
  let Ψ : MvPolynomial A z.A →+* E :=
    (MvPolynomial.aeval v).toRingHom.comp (MvPolynomial.map z.φ)
  have h2 : ∀ p, MvPolynomial.aeval v (onePointZMod_6 z (MvPolynomial.map z.A.subtype p)) = Ψ p :=
      fun p => by
    rw [mvPolynomialIdentity_358]
    rfl
  rw [h1, h2, matrixDetIdentity_13]
  congr 1
  funext m
  rw [← ha' m, h2]

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : MatrixIsSymmHermiteHermiteData F K}
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)} {z : PointImpl P.L F}

omit [NumberField F] in
private theorem coeffMemMvPolynomial (hAevalIffMembership : ∀ a, ∀ f ∈ z.A, aevalIff_8 P a f ∈ z.A)
    (hinv : ∀ m : ℕ, ((m.factorial : P.L))⁻¹ ∈ z.A) {f : P.L} (hf : f ∈ z.A) (m : ℕ) :
    coeffImpl P f m ∈ (MvPolynomial.map (σ := 𝓑.CardCarrier) z.A.subtype).range := by
  have step : ∀ p ∈ (MvPolynomial.map (σ := 𝓑.CardCarrier) z.A.subtype).range,
      mvPolynomialCardCarrier_2 P p ∈ (MvPolynomial.map (σ := 𝓑.CardCarrier) z.A.subtype).range := by
    rintro _ ⟨p, rfl⟩
    refine Subring.sum_mem _ fun a _ =>
      Subring.mul_mem _ ⟨MvPolynomial.X a, MvPolynomial.map_X _ _⟩
        (Subring.sum_mem _ fun β _ => ?_)
    have hc : aevalIff_8 P a ((MvPolynomial.map z.A.subtype p).coeff β) ∈ z.A := by
      rw [MvPolynomial.coeff_map]
      exact hAevalIffMembership a _ (p.coeff β).2
    exact ⟨MvPolynomial.monomial β ⟨_, hc⟩, MvPolynomial.map_monomial _ _ _⟩
  have it : ∀ n, (mvPolynomialCardCarrier_2 P)^[n] (MvPolynomial.C f) ∈
      (MvPolynomial.map (σ := 𝓑.CardCarrier) z.A.subtype).range := by
    intro n
    induction n with
    | zero => exact ⟨MvPolynomial.C ⟨f, hf⟩, MvPolynomial.map_C _ _⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih
  rw [coeffImpl, MvPolynomial.smul_eq_C_mul]
  exact Subring.mul_mem _ ⟨MvPolynomial.C ⟨_, hinv m⟩, MvPolynomial.map_C _ _⟩ (it m)

end NumberFieldCardCarrierCondition_14

open NumberFieldCardCarrierCondition_14 in
theorem hevalHcoeff : NumberFieldCardCarrierCondition_14 := by
  intro F K _ _ _ _ 𝓑 y H q P z v S hAIdentity_2 hRangeBoundEqOnePoint heval hcoeff hderImpl
  have hAevalIffMembership : ∀ a, ∀ f ∈ z.A, aevalIff_8 P a f ∈ z.A := fun a f hf => (hderImpl ⟨f, hf⟩).choose a
  have hToLocalInverseIdentity : ∀ (f : P.L) (hf : f ∈ z.A),
      PowerSeries.derivative (R := AlgebraicClosure F) (S ⟨f, hf⟩) =
        ∑ a, PowerSeries.C (v a) * S ⟨_, hAevalIffMembership a f hf⟩ :=
    fun f hf => (hderImpl ⟨f, hf⟩).choose_spec
  have hx : ∀ j, ∀ f ∈ (q j).1,
      P.x (.inl j) f ∈ z.A ∧ z.val (P.x (.inl j) f) = valueImpl (q j) f :=
    fun j f hf => heval.mem (.inl j) f hf
  have ht : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hAIdentity_2 j).2.2 𝓑.t (Or.inl rfl)).1
  have hs : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b =>
    mul_mem (pow_mem (ht j) _)
      ((hAIdentity_2 j).2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  have hnatImpl : ∀ n : ℕ, (n : P.L) ∈ z.A ∧ z.val (n : P.L) = n := fun n => by
    have := heval.const (n : F)
    rwa [map_natCast] at this
  have primeCondition_26 : ∀ e,
      formallyUnramifiedIdeal P e ∈ z.A ∧ z.val (formallyUnramifiedIdeal P e) = ∏ j, ((e : F) - valueImpl (q j) 𝓑.t) := fun e => by
    have hm : ∀ j ∈ Finset.univ, (e : P.L) - P.x (.inl j) 𝓑.t ∈ z.A := fun j _ =>
      z.A.sub_mem (hnatImpl e).1 (hx j _ (ht j)).1
    refine ⟨z.A.prod_mem hm, ?_⟩
    rw [formallyUnramifiedIdeal, prodIdentity_4 z _ _ hm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [valuationBound_11 z (hnatImpl e).1 (hx j _ (ht j)).1, (hnatImpl e).2, (hx j _ (ht j)).2]
  have hDetDistinct : z.val (formallyUnramifiedIdeal P 0) ≠ 0 := by
    rw [(primeCondition_26 0).2]
    exact Finset.prod_ne_zero_iff.2 fun j _ =>
      sub_ne_zero.2 (hRangeBoundEqOnePoint.2.1 j 0 (Nat.zero_le _)).symm
  have h0 : formallyUnramifiedIdeal P 0 ≠ 0 := fun h => hDetDistinct (by rw [h, valueEqZero_2])
  have hquot : ∀ e, formallyUnramifiedIdeal P e / formallyUnramifiedIdeal P 0 ∈ z.A := fun e => by
    rw [div_eq_mul_inv]
    exact z.A.mul_mem (primeCondition_26 e).1 (heval.inv _ (primeCondition_26 0).1 hDetDistinct)
  have hinv : ∀ m : ℕ, ((m.factorial : P.L))⁻¹ ∈ z.A := fun m =>
    heval.inv _ (hnatImpl _).1 (by rw [(hnatImpl _).2]; exact_mod_cast Nat.factorial_ne_zero m)
  let ψ : ∀ j, (q j).1 →+* PowerSeries (AlgebraicClosure F) := fun j => S.comp
    { toFun := fun f => ⟨P.x (.inl j) f, (hx j f f.2).1⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hψ : ∀ j (f : (q j).1), ψ j f = S ⟨P.x (.inl j) f, (hx j f f.2).1⟩ := fun j f => rfl
  let u : 𝓑.CardCarrier → PowerSeries (AlgebraicClosure F) := fun j => ψ j ⟨𝓑.t, ht j⟩
  let φ : ℕ → PowerSeries (AlgebraicClosure F) := fun e => S ⟨_, hquot e⟩
  set V : Matrix 𝓑.CardCarrier 𝓑.CardCarrier P.L := Matrix.of fun j b => inlIdentity P (.inl j) b with hV
  have hdetImpl : V.det ≠ 0 := by
    let idealMvPolynomial_9 : Matrix 𝓑.CardCarrier 𝓑.CardCarrier z.A :=
      Matrix.of fun j b => ⟨P.x (.inl j) (𝓑.s b), (hx j _ (hs j b)).1⟩
    have e1 : V.det = z.A.subtype idealMvPolynomial_9.det := by
      rw [RingHom.map_det]
      rfl
    have e2 : z.φ idealMvPolynomial_9.det = (Matrix.of fun j b => valueImpl (q j) (𝓑.s b)).det := by
      rw [RingHom.map_det]
      congr 1
      ext j b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, idealMvPolynomial_9]
      rw [← pointEq z, (hx j _ (hs j b)).2]
    intro h
    apply hRangeBoundEqOnePoint.2.2
    rw [← e2, e1] at *
    have : idealMvPolynomial_9.det = 0 := by simpa using h
    rw [this, map_zero]
  have hMatrixDistinct_2 : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (Ne.isUnit hdetImpl)
  have hAevalIffIdentity_6 : ∀ a j, aevalIff_8 P a (P.x (.inl j) 𝓑.t) = V⁻¹ a j := fun a j => by
    rw [ArithmeticConditionCondition_26.aevalIffEqMatrix_2, 𝓑.hOneIdentity, map_one, mul_one]
  have hdu : ∀ j, PowerSeries.derivative (R := AlgebraicClosure F) (u j) =
      ∑ a, PowerSeries.C (v a) * S ⟨_, hAevalIffMembership a _ (hx j _ (ht j)).1⟩ := fun j => hToLocalInverseIdentity _ _
  refine ⟨ψ, u, φ, fun j h => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro j f
    rw [hψ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff]
    have : coeffImpl P (P.x (.inl j) f) 0 =
        MvPolynomial.map z.A.subtype (MvPolynomial.C ⟨_, (hx j f f.2).1⟩) := by
      simp [coeffImpl]
    rw [this, mvPolynomialIdentity_358, MvPolynomial.map_C, MvPolynomial.aeval_C, ← pointEq z,
      (hx j f f.2).2]
  · intro j f h
    rw [hψ, hψ, hToLocalInverseIdentity, hdu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (⟨_, hAevalIffMembership a _ (hx j f f.2).1⟩ : z.A) =
        ⟨_, (hx j _ h).1⟩ * ⟨_, hAevalIffMembership a _ (hx j _ (ht j)).1⟩ := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul]
      rw [hAevalIffIdentity_6, ArithmeticConditionCondition_26.aevalIffEqMatrix_2, mul_comm]
    rw [this, map_mul]
    ring
  · intro b h
    have hsum : ∀ a,
        (∑ j, (⟨_, hAevalIffMembership a _ (hx j _ (ht j)).1⟩ : z.A) * ⟨_, (hx j _ (h j)).1⟩) =
          if a = b then 1 else 0 := by
      intro a
      apply Subtype.ext
      have : (V⁻¹ * V) a b = ∑ j, V⁻¹ a j * P.x (.inl j) (𝓑.s b) := by
        simp [Matrix.mul_apply, hV, inlIdentity]
      rw [hMatrixDistinct_2, Matrix.one_apply] at this
      push_cast
      simp only [hAevalIffIdentity_6]
      rw [← this]
      split_ifs <;> rfl
    calc ∑ j, ψ j ⟨_, h j⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (u j)
        = ∑ a, PowerSeries.C (v a) * S (∑ j,
            (⟨_, hAevalIffMembership a _ (hx j _ (ht j)).1⟩ : z.A) * ⟨_, (hx j _ (h j)).1⟩) := by
          simp_rw [hdu, Finset.mul_sum, map_sum, map_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hψ]
          ring
      _ = PowerSeries.C (v b) := by
          simp_rw [hsum, apply_ite S, map_one, map_zero, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro e _
    have hS : ∀ e, S ⟨_, (primeCondition_26 e).1⟩ =
        ∏ j, ((e : PowerSeries (AlgebraicClosure F)) - u j) := fun e => by
      have : (⟨_, (primeCondition_26 e).1⟩ : z.A) = ∏ j, ((e : z.A) - ⟨_, (hx j _ (ht j)).1⟩) := by
        apply Subtype.ext
        simp [formallyUnramifiedIdeal]
      rw [this, map_prod]
      simp only [map_sub, map_natCast]
      rfl
    have h1 : ∏ j, -u j = S ⟨_, (primeCondition_26 0).1⟩ := by
      rw [hS]
      simp
    rw [h1, ← map_mul, ← hS]
    congr 1
    apply Subtype.ext
    exact div_mul_cancel₀ _ h0
  · intro e _ D
    rw [mvPolynomialCardCarrier, subtypeRange_2 z v _ (fun m => coeffMemMvPolynomial hAevalIffMembership hinv (hquot e) m)]
    congr 1
    funext m
    exact (hcoeff ⟨_, hquot e⟩ m).symm

end Corollaries.Curves
