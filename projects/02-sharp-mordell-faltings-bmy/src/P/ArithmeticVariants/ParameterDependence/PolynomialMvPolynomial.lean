module
public import P.ArithmeticVariants.ParameterDependence.ArithmeticVariantsCondition
public import P.ArithmeticVariants.ParameterDependence.Lift
public import P.ArithmeticVariants.ParameterDependence.IsClosedIsOpenCondition
public import P.ArithmeticVariants.ParameterDependence.Matrix
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
namespace IsUnitIffNatAbsEqCardUniqueTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.Variants.Toolkit.ParameterDependence.SmulModByMonicModByMonicHomApplyTheory Arithmetic.Variants.Toolkit.ParameterDependence.ConstantHAbcStatementCondition
open Fintype (card)

section PairFilterLogUpdateCommData
variable {τ : Type} {w : ℕ}

def SizedCondition_2 (w e : ℕ) (F : Polynomial (MvPolynomial τ ℤ)) : Prop := SizedImpl (w ^ e) (w ^ e) F

private theorem powBoundInProof_943 (hw : 4 ≤ w) (e : ℕ) : 4 * w ^ e ≤ w ^ (e + 1) := by
  rw [pow_succ, mul_comm 4]
  exact Nat.mul_le_mul_left _ hw

private theorem oneLePow_33 (hw : 4 ≤ w) (e : ℕ) : 1 ≤ w ^ e := Nat.one_le_pow _ _ (by omega)

theorem sizedCondition_3 (hw : 4 ≤ w) {e e' : ℕ} (h : e ≤ e') {F : Polynomial (MvPolynomial τ ℤ)}
    (hF : SizedCondition_2 w e F) : SizedCondition_2 w e' F :=
  sizedInProof hF (Nat.pow_le_pow_right (by omega) h) (Nat.pow_le_pow_right (by omega) h)

theorem sizedCondition_5 {e d b : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (hF : SizedImpl d b F)
    (hd : d ≤ w ^ e) (hb : b ≤ w ^ e) : SizedCondition_2 w e F :=
  sizedInProof hF hd hb

theorem sizedCondition_6 (hw : 4 ≤ w) {e : ℕ} {F G : Polynomial (MvPolynomial τ ℤ)} (hF : SizedCondition_2 w e F)
    (hG : SizedCondition_2 w e G) : SizedCondition_2 w (e + 1) (F + G) := by
  have h4 := powBoundInProof_943 hw e
  have h1 := oneLePow_33 hw e
  exact sizedInProof (sizedInProof_13 hF hG) (by omega) (by omega)

theorem sizedCondition_4 (hw : 4 ≤ w) {e : ℕ} {F G : Polynomial (MvPolynomial τ ℤ)} (hF : SizedCondition_2 w e F)
    (hG : SizedCondition_2 w e G) : SizedCondition_2 w (e + 1) (F * G) := by
  have h4 := powBoundInProof_943 hw e
  have h1 := oneLePow_33 hw e
  exact sizedInProof (sizedInProof_3 hF hG) (by omega) (by omega)

theorem sizedCondition_7 (hw : 4 ≤ w) {e k : ℕ} {F : Polynomial (MvPolynomial τ ℤ)}
    (hF : IsClosedIsOpenCondition (w ^ e) (w ^ e) k F) (hk : k ≤ w) : SizedCondition_2 w (e + 3) F := by
  have h1 := oneLePow_33 hw e
  have e3Impl : w ^ (e + 3) = w * (w * (w * w ^ e)) := by ring
  have hkA := Nat.mul_le_mul_right (w ^ e) hk
  have hwA := Nat.mul_le_mul_right (w * w ^ e) hw
  have hA : w ^ e ≤ w * w ^ e := Nat.le_mul_of_pos_left _ (by omega)
  have hB : w * w ^ e ≤ w * (w * w ^ e) := Nat.le_mul_of_pos_left _ (by omega)
  refine sizedInProof hF ?_ ?_
  · rw [e3Impl]
    exact hkA.trans (hB.trans (Nat.le_mul_of_pos_left _ (by omega)))
  · rw [e3Impl]
    refine Nat.mul_le_mul hk ?_
    nlinarith

theorem sizedCondition (hw : 4 ≤ w) {e k : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (hF : SizedCondition_2 w e F)
    (hk : k ≤ w) : SizedCondition_2 w (e + 3) (F ^ k) := by
  have h := succPowSucc_17 (mvPolynomialInProof_588 (τ := τ) (w ^ e) (w ^ e)) hF k
  rw [zero_add, one_mul] at h
  exact sizedCondition_7 hw h hk

theorem sizedConditionMembership {ι : Type} (hw : 4 ≤ w) {e : ℕ} (he : 2 ≤ e) (u : Finset ι)
    (f : ι → Polynomial (MvPolynomial τ ℤ)) (hu : u.card ≤ 2 ^ (w ^ 2)) (hf : ∀ i ∈ u, SizedCondition_2 w e (f i)) :
    SizedCondition_2 w (e + 1) (∑ i ∈ u, f i) := by
  have h := sizedMembership_3 u (fun _ => (1 : ℤ)) (e := w ^ 2) (by simpa using hu) f hf
  simp only [one_smul] at h
  have h2 : w ^ 2 ≤ w ^ e := Nat.pow_le_pow_right (by omega) he
  have h4 := powBoundInProof_943 hw e
  exact sizedInProof h (by omega) (by omega)

private theorem factorialLePow_14 (hw : 4 ≤ w) {k : ℕ} (hk : k ≤ w) : k.factorial ≤ 2 ^ (w ^ 2) :=
  calc k.factorial ≤ k ^ k := Nat.factorial_le_pow k
    _ ≤ w ^ w := (Nat.pow_le_pow_left hk k).trans (Nat.pow_le_pow_right (by omega) hk)
    _ ≤ (2 ^ w) ^ w := Nat.pow_le_pow_left Nat.lt_two_pow_self.le w
    _ = 2 ^ (w ^ 2) := by rw [← pow_mul, sq]

theorem sizedConditionDet {κ : Type} [Fintype κ] [DecidableEq κ] (hw : 4 ≤ w) {e : ℕ} (he : 2 ≤ e) (hκ : card κ ≤ w)
    (M : Matrix κ κ (Polynomial (MvPolynomial τ ℤ))) (hM : ∀ i j, SizedCondition_2 w e (M i j)) :
    SizedCondition_2 w (e + 4) M.det := by
  rw [Matrix.det_apply]
  have htermImpl : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm κ)), SizedImpl (w ^ (e + 3)) (w ^ (e + 3)) (∏ i, M (p i) i) := by
    intro p _
    have h := sumMemProd_4 (fun i => M (p i) i) (fun i => hM (p i) i) (fun _ => 1) Finset.univ
    simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    exact sizedCondition_7 hw h hκ
  have hc : ∑ p ∈ (Finset.univ : Finset (Equiv.Perm κ)), ((Equiv.Perm.sign p : ℤˣ) : ℤ).natAbs ≤ 2 ^ (w ^ 2) := by
    simp only [Int.isUnit_iff_natAbs_eq.mp (Units.isUnit _), Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_perm]
    exact factorialLePow_14 hw hκ
  have h := sizedMembership_3 Finset.univ (fun p => ((Equiv.Perm.sign p : ℤˣ) : ℤ)) hc _ htermImpl
  simp only [Units.smul_def]
  have h2 : w ^ 2 ≤ w ^ (e + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 := powBoundInProof_943 hw (e + 3)
  rw [show e + 3 + 1 = e + 4 by ring] at h3
  exact sizedInProof h (Nat.pow_le_pow_right (by omega) (by omega)) (by omega)

end PairFilterLogUpdateCommData

section DepStdCondition_2
variable {γ σ ι : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))

def polynomialMvPolynomial_7 (l : σ ⊕ Fin r) : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  ∏ l' ∈ Finset.univ.erase l, LocLocalTensorTensorData.lift Sum.inl (𝒮.A l')

def valuationEqSubring : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  LocLocalTensorTensorData.lift Sum.inl (Polynomial.derivative 𝒮.W) * LocLocalTensorTensorData.lift Sum.inl 𝒮.B * ∏ l, LocLocalTensorTensorData.lift Sum.inl (𝒮.A l)

def polynomialMvPolynomial_78 (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  LocLocalTensorTensorData.polynomialMvPolynomial_24 𝒮 Sum.inl Z l * polynomialMvPolynomial_7 𝒮 l

def mvPolynomialInProof_962 (j : Fin s) : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ := Sum.elim 0 (Pi.single j 1)

def matrixPolynomial_3 (I : Fin s → σ ⊕ Fin r) : Matrix (Fin s) (Fin s) (Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) :=
  Matrix.of fun j i => polynomialMvPolynomial_78 𝒮 (mvPolynomialInProof_962 j) (I i)

def polynomialMvPolynomial_82 (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  (DetFromBlocksInvOfEqNonsingInvTheory.matrixInProof_663 (matrixPolynomial_3 𝒮 I) (fun i => polynomialMvPolynomial_78 𝒮 Z (I i)) (fun j => polynomialMvPolynomial_78 𝒮 (mvPolynomialInProof_962 j) l)
    (polynomialMvPolynomial_78 𝒮 Z l)).det

variable {K : Type} [Field K] (p : γ ⊕ ι → K) (t : Fin s → K) (θ : K)

omit [Fintype γ] in
private theorem polynomialIdentity_199 (F : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) :
    evalDerivation p t θ F = Polynomial.eval₂RingHom (derivationInProof_2 p t) θ F := rfl

omit [Fintype γ] [DecidableEq σ] in
theorem inlPolynomial : evalDerivation p t θ (valuationEqSubring (ι := ι) 𝒮) = evalDerivation (p ∘ Sum.inl) t θ (Polynomial.derivative 𝒮.W) *
    evalDerivation (p ∘ Sum.inl) t θ 𝒮.B * ∏ l, evalDerivation (p ∘ Sum.inl) t θ (𝒮.A l) := by
  simp only [valuationEqSubring, polynomialIdentity_199, map_mul, map_prod]
  simp only [← polynomialIdentity_199, LocLocalTensorTensorData.elimIdentity_17]

theorem valuationIdentityInl_2 (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (l : σ ⊕ Fin r)
    (h : evalDerivation p t θ (valuationEqSubring (ι := ι) 𝒮) ≠ 0) :
    evalDerivation p t θ (polynomialMvPolynomial_78 𝒮 Z l) =
      𝒮.valuationIdentity_9 (p ∘ Sum.inl) t θ (fun k => derivationInProof_2 p t (Z k)) l * evalDerivation p t θ (valuationEqSubring (ι := ι) 𝒮) := by
  rw [inlPolynomial] at h ⊢
  have hW := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hB := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hA : ∀ l, evalDerivation (p ∘ Sum.inl) t θ (𝒮.A l) ≠ 0 := fun l =>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) l (Finset.mem_univ l)
  have hc : evalDerivation p t θ (polynomialMvPolynomial_7 (ι := ι) 𝒮 l) =
      ∏ l' ∈ Finset.univ.erase l, evalDerivation (p ∘ Sum.inl) t θ (𝒮.A l') := by
    simp only [polynomialMvPolynomial_7, polynomialIdentity_199, map_prod]
    simp only [← polynomialIdentity_199, LocLocalTensorTensorData.elimIdentity_17]
  rw [polynomialMvPolynomial_78, polynomialIdentity_199, map_mul, ← polynomialIdentity_199, ← polynomialIdentity_199, hc,
    LocLocalTensorTensorData.embEqValuationIdentity 𝒮 Sum.inl p t θ Z l hW (hA l) hB,
    ← Finset.mul_prod_erase Finset.univ (fun l => evalDerivation (p ∘ Sum.inl) t θ (𝒮.A l)) (Finset.mem_univ l)]
  ring

omit [Fintype γ] in
theorem derivationGt_4 (j : Fin s) : (fun k => derivationInProof_2 p t (mvPolynomialInProof_962 (ι := ι) j k)) = Sum.elim (0 : γ → K) (Pi.single j 1) := by
  funext k
  rcases k with k | k
  · simp [mvPolynomialInProof_962]
  · by_cases h : k = j
    · subst h; simp [mvPolynomialInProof_962]
    · simp [mvPolynomialInProof_962, h]

theorem matrixIdentity_1159 {R : Type} [CommRing R] {m : ℕ} (x : R) (M : Matrix (Fin m) (Fin m) R) (a c : Fin m → R) (α : R) :
    DetFromBlocksInvOfEqNonsingInvTheory.matrixInProof_663 (x • M) (x • a) (x • c) (x * α) = x • DetFromBlocksInvOfEqNonsingInvTheory.matrixInProof_663 M a c α := by
  ext (i | i) (j | j) <;> simp [DetFromBlocksInvOfEqNonsingInvTheory.matrixInProof_663]

theorem matrixPolynomialDet (I : Fin s → σ ⊕ Fin r) (h : evalDerivation p t θ (valuationEqSubring (ι := ι) 𝒮) ≠ 0) :
    evalDerivation p t θ (matrixPolynomial_3 (ι := ι) 𝒮 I).det = evalDerivation p t θ (valuationEqSubring (ι := ι) 𝒮) ^ s * 𝒮.adjugateEqPerm (p ∘ Sum.inl) t θ I := by
  rw [polynomialIdentity_199, RingHom.map_det]
  have hM : (Polynomial.eval₂RingHom (derivationInProof_2 p t) θ).mapMatrix (matrixPolynomial_3 (ι := ι) 𝒮 I) =
      evalDerivation p t θ (valuationEqSubring (ι := ι) 𝒮) •
        Matrix.of fun j i => 𝒮.valuationIdentity_9 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i) := by
    ext j i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, matrixPolynomial_3, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      ← polynomialIdentity_199, valuationIdentityInl_2 𝒮 p t θ _ _ h, derivationGt_4]
    ring
  rw [hM, Matrix.det_smul, Fintype.card_fin]
  rfl

theorem matrixValuationIdentity_2 (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (I : Fin s → σ ⊕ Fin r)
    (l : σ ⊕ Fin r) (h : evalDerivation p t θ (valuationEqSubring (ι := ι) 𝒮) ≠ 0) :
    evalDerivation p t θ (polynomialMvPolynomial_82 𝒮 Z I l) = evalDerivation p t θ (valuationEqSubring (ι := ι) 𝒮) ^ (s + 1) *
      (DetFromBlocksInvOfEqNonsingInvTheory.matrixInProof_663 (Matrix.of fun j i => 𝒮.valuationIdentity_9 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i))
        (fun i => 𝒮.valuationIdentity_9 (p ∘ Sum.inl) t θ (fun k => derivationInProof_2 p t (Z k)) (I i))
        (fun j => 𝒮.valuationIdentity_9 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) l)
        (𝒮.valuationIdentity_9 (p ∘ Sum.inl) t θ (fun k => derivationInProof_2 p t (Z k)) l)).det := by
  rw [polynomialMvPolynomial_82, polynomialIdentity_199, DetFromBlocksInvOfEqNonsingInvTheory.matrixIdentity_585]
  set x := evalDerivation p t θ (valuationEqSubring (ι := ι) 𝒮)
  have e : DetFromBlocksInvOfEqNonsingInvTheory.matrixInProof_663 ((matrixPolynomial_3 (ι := ι) 𝒮 I).map (Polynomial.eval₂RingHom (derivationInProof_2 p t) θ))
      ((Polynomial.eval₂RingHom (derivationInProof_2 p t) θ) ∘ fun i => polynomialMvPolynomial_78 𝒮 Z (I i))
      ((Polynomial.eval₂RingHom (derivationInProof_2 p t) θ) ∘ fun j => polynomialMvPolynomial_78 𝒮 (mvPolynomialInProof_962 j) l)
      ((Polynomial.eval₂RingHom (derivationInProof_2 p t) θ) (polynomialMvPolynomial_78 𝒮 Z l)) =
      DetFromBlocksInvOfEqNonsingInvTheory.matrixInProof_663 (x • Matrix.of fun j i => 𝒮.valuationIdentity_9 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i))
        (x • fun i => 𝒮.valuationIdentity_9 (p ∘ Sum.inl) t θ (fun k => derivationInProof_2 p t (Z k)) (I i))
        (x • fun j => 𝒮.valuationIdentity_9 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) l)
        (x * 𝒮.valuationIdentity_9 (p ∘ Sum.inl) t θ (fun k => derivationInProof_2 p t (Z k)) l) := by
    congr 1
    · ext j i
      simp only [Matrix.map_apply, matrixPolynomial_3, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← polynomialIdentity_199,
        valuationIdentityInl_2 𝒮 p t θ _ _ h, derivationGt_4, x]
      ring
    · funext i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← polynomialIdentity_199,
        valuationIdentityInl_2 𝒮 p t θ _ _ h, x]
      ring
    · funext j
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← polynomialIdentity_199,
        valuationIdentityInl_2 𝒮 p t θ _ _ h, derivationGt_4, x]
      ring
    · rw [← polynomialIdentity_199, valuationIdentityInl_2 𝒮 p t θ _ _ h]
      ring
  rw [e, matrixIdentity_1159, Matrix.det_smul]
  simp

omit [Fintype γ] [DecidableEq σ] in
theorem regularIffCoeff (c : γ → K) (l : σ ⊕ Fin r) (hW : evalDerivation c t θ 𝒮.W = 0) :
    𝒮.RegularImpl c t θ ↔ evalDerivation c t θ (Polynomial.derivative 𝒮.W) * evalDerivation c t θ 𝒮.B *
      ∏ l, evalDerivation c t θ (𝒮.A l) ≠ 0 := by
  simp only [FieldCharZeroCharZeroData.RegularImpl, FieldCharZeroCharZeroData.coordImpl, hW, true_and, ne_eq, div_eq_zero_iff, not_or, mul_eq_zero,
    Finset.prod_eq_zero_iff, Finset.mem_univ, not_exists]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, (h2 l).2⟩, fun l => (h2 l).1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun l => ⟨h3 l, h2⟩⟩

end DepStdCondition_2

section Values
variable {S S' V : Type} [Field S] [Field S'] [Algebra S S'] [Fintype V] [DecidableEq V]

theorem addGtAlgebraMap {n : ℕ} (Y : (V → Fin (n + 1)) → S) (x : V → S') (m : S') (hm : m ≠ 0) :
    m ^ n * aeval (fun v => x v / m) (∑ μ ∈ Finset.univ.filter (fun μ : V → Fin (n + 1) => ∑ i, (μ i : ℕ) ≤ n),
      monomial (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)) (Y μ)) =
    ∑ μ ∈ Finset.univ.filter (fun μ : V → Fin (n + 1) => ∑ i, (μ i : ℕ) ≤ n),
      algebraMap S S' (Y μ) * ((∏ v, x v ^ (μ v : ℕ)) * m ^ (n - ∑ v, (μ v : ℕ))) := by
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hμ' : ∑ v, (μ v : ℕ) ≤ n := (Finset.mem_filter.mp hμ).2
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Finsupp.coe_equivFunOnFinite_symm, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ hm hμ']
  field_simp

end Values

theorem sumIdentity_669 {K : Type} [Field K] {n : ℕ} (N d m : K) (hd : d ≠ 0) (q : Fin n → K) :
    N ^ n * m ^ n + ∑ k : Fin n, m ^ n * q k * N ^ (k : ℕ) * d ^ (n - k) =
      d ^ n * m ^ n * ((N / d) ^ n + ∑ k : Fin n, q k * (N / d) ^ (k : ℕ)) := by
  rw [mul_add, Finset.mul_sum]
  congr 1
  · rw [div_pow]
    field_simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    have e : d ^ n = d ^ (k : ℕ) * d ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' k.2.le]
    rw [e, div_pow]
    field_simp

section Main
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))

def mvPolynomialInProof_786 (n : ℕ) (b : Fin (card σ)) : γ ⊕ Fin s → MvPolynomial ((γ ⊕ CardCarrier_3 γ σ s r n) ⊕ Fin s) ℤ :=
  Sum.elim (fun k => X (Sum.inl (Sum.inr (Sum.inl (b, k))))) 0

def polynomialMvPolynomial_84 {n : ℕ} (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n) :
    Polynomial (MvPolynomial ((γ ⊕ CardCarrier_3 γ σ s r n) ⊕ Fin s) ℤ) :=
  ∑ m ∈ Finset.univ.filter (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    Polynomial.C (X (Sum.inl (Sum.inr (Sum.inr (Sum.inl (b, I, l, k, m)))))) *
      ((∏ I', (matrixPolynomial_3 𝒮 I').det ^ (m I' : ℕ)) * (matrixPolynomial_3 𝒮 I).det ^ (n - ∑ I', (m I' : ℕ)))

def polynomialMvPolynomial_75 (n : ℕ) (I : Fin s → σ ⊕ Fin r) : Polynomial (MvPolynomial ((γ ⊕ CardCarrier_3 γ σ s r n) ⊕ Fin s) ℤ) :=
  valuationEqSubring 𝒮 * (matrixPolynomial_3 𝒮 I).det

def polynomialMvPolynomial_67 (n : ℕ) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ CardCarrier_3 γ σ s r n) ⊕ Fin s) ℤ) :=
  polynomialMvPolynomial_82 𝒮 (mvPolynomialInProof_786 n b) I l ^ n * (matrixPolynomial_3 𝒮 I).det ^ n +
    ∑ k : Fin n, polynomialMvPolynomial_84 𝒮 b I l k * polynomialMvPolynomial_82 𝒮 (mvPolynomialInProof_786 n b) I l ^ (k : ℕ) * polynomialMvPolynomial_75 𝒮 n I ^ (n - k)

variable {n : ℕ} {S S' : Type} [Field S] [Field S'] [Algebra S S'] (c : γ → S) (u : CardCarrier_3 γ σ s r n → S)
  (t : Fin s → S') (ϑ : S')

theorem algebraMapValuationIdentity (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r)
    (hΔ : evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (valuationEqSubring (ι := CardCarrier_3 γ σ s r n) 𝒮) ≠ 0)
    (hminImpl : 𝒮.adjugateEqPerm (algebraMap S S' ∘ c) t ϑ I ≠ 0) (y : Fin s → S')
    (hy : ∀ j, 𝒮.valuationIdentity_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ cardInProof_32 u b) y) (I j) = 0) :
    evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (polynomialMvPolynomial_67 𝒮 n b I l) =
      evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (polynomialMvPolynomial_75 𝒮 n I) ^ n *
        evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (matrixPolynomial_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I).det ^ n *
      (𝒮.valuationIdentity_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ cardInProof_32 u b) y) l ^ n +
        ∑ k, aeval (fun I' => 𝒮.adjugateEqPerm (algebraMap S S' ∘ c) t ϑ I' / 𝒮.adjugateEqPerm (algebraMap S S' ∘ c) t ϑ I)
          (cardMvPolynomial u b I l k) * 𝒮.valuationIdentity_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ cardInProof_32 u b) y) l ^ (k : ℕ)) := by
  set p := algebraMap S S' ∘ Sum.elim c u with hp
  have hpc : p ∘ Sum.inl = algebraMap S S' ∘ c := rfl
  set Δ := evalDerivation p t ϑ (valuationEqSubring (ι := CardCarrier_3 γ σ s r n) 𝒮) with hPeriodPairIdentity_2
  have hmm : ∀ I', evalDerivation p t ϑ (matrixPolynomial_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I').det =
      Δ ^ s * 𝒮.adjugateEqPerm (algebraMap S S' ∘ c) t ϑ I' := fun I' => matrixPolynomialDet 𝒮 p t ϑ I' hΔ
  set iffIdealMemSpanSingleton := evalDerivation p t ϑ (matrixPolynomial_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I).det with evalDerivationMatrixPolynomial
  have hmI : iffIdealMemSpanSingleton ≠ 0 := by rw [evalDerivationMatrixPolynomial, hmm]; exact mul_ne_zero (pow_ne_zero _ hΔ) hminImpl
  have hdir : (fun k => derivationInProof_2 p t (mvPolynomialInProof_786 (s := s) (r := r) n b k)) = Sum.elim (algebraMap S S' ∘ cardInProof_32 u b) 0 := by
    funext k
    rcases k with k | k <;> simp [mvPolynomialInProof_786, derivationInProof_2, p, cardInProof_32]
  have hN := matrixValuationIdentity_2 𝒮 p t ϑ (mvPolynomialInProof_786 n b) I l hΔ
  rw [hdir, hpc] at hN
  have hy' : ∀ j, 𝒮.valuationIdentity_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ cardInProof_32 u b) 0) (I j) +
      ∑ j', y j' * 𝒮.valuationIdentity_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j' 1)) (I j) = 0 := fun j => by
    rw [← LocLocalTensorTensorData.valuationIdentityIdentity_13]
    exact hy j
  have hbdImpl := DetFromBlocksInvOfEqNonsingInvTheory.detEqMatrix_6 (Matrix.of fun j i =>
    𝒮.valuationIdentity_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)) hminImpl
    (fun i => 𝒮.valuationIdentity_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ cardInProof_32 u b) 0) (I i))
    (fun j => 𝒮.valuationIdentity_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) l)
    (𝒮.valuationIdentity_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ cardInProof_32 u b) 0) l) y hy'
  have hx : evalDerivation p t ϑ (polynomialMvPolynomial_82 𝒮 (mvPolynomialInProof_786 n b) I l) / (Δ * iffIdealMemSpanSingleton) =
      𝒮.valuationIdentity_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ cardInProof_32 u b) y) l := by
    rw [hN, ← hbdImpl, evalDerivationMatrixPolynomial, hmm, LocLocalTensorTensorData.valuationIdentityIdentity_13 𝒮 (algebraMap S S' ∘ c) t ϑ (algebraMap S S' ∘ cardInProof_32 u b) y l]
    have hm' : (Matrix.of fun j i =>
        𝒮.valuationIdentity_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det ≠ 0 := hminImpl
    field_simp
    simp only [FieldCharZeroCharZeroData.adjugateEqPerm, ← hPeriodPairIdentity_2]
    ring
  have hD : evalDerivation p t ϑ (polynomialMvPolynomial_75 𝒮 n I) = Δ * iffIdealMemSpanSingleton := Polynomial.eval₂_mul _ _
  have hH : ∀ k : Fin n, evalDerivation p t ϑ (polynomialMvPolynomial_84 𝒮 b I l k) =
      iffIdealMemSpanSingleton ^ n * aeval (fun I' => 𝒮.adjugateEqPerm (algebraMap S S' ∘ c) t ϑ I' / 𝒮.adjugateEqPerm (algebraMap S S' ∘ c) t ϑ I)
        (cardMvPolynomial u b I l k) := by
    intro k
    have infinitePlaceInProof_41 : (fun I' => 𝒮.adjugateEqPerm (algebraMap S S' ∘ c) t ϑ I' / 𝒮.adjugateEqPerm (algebraMap S S' ∘ c) t ϑ I) =
        fun I' => evalDerivation p t ϑ (matrixPolynomial_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I').det / iffIdealMemSpanSingleton := by
      funext I'
      rw [evalDerivationMatrixPolynomial, hmm, hmm, mul_div_mul_left _ _ (pow_ne_zero _ hΔ)]
    rw [infinitePlaceInProof_41, show cardMvPolynomial u b I l k = ∑ m ∈ Finset.univ.filter
      (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
        monomial (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) (u (.inr (.inl (b, I, l, k, m)))) from rfl,
      addGtAlgebraMap (fun m => u (.inr (.inl (b, I, l, k, m))))
        (fun I' => evalDerivation p t ϑ (matrixPolynomial_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I').det) iffIdealMemSpanSingleton hmI]
    simp only [polynomialMvPolynomial_84, polynomialIdentity_199, map_sum, map_mul, map_prod, map_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    simp [derivationInProof_2, p]
  rw [polynomialIdentity_199, polynomialMvPolynomial_67]
  simp only [map_add, map_mul, map_pow, map_sum, ← polynomialIdentity_199, hH, hD]
  rw [sumIdentity_669 _ _ _ (mul_ne_zero hΔ hmI), hx]

end Main

section Bounds
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) {w g : ℕ}

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem sizedConditionLift {ι : Type} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : SizedImpl g (g + g) h)
    (hg : g + g ≤ w ^ 2) : SizedCondition_2 w 2 (LocLocalTensorTensorData.lift (π := γ ⊕ ι) (s := s) Sum.inl h) :=
  sizedCondition_5 (LocLocalTensorTensorData.sizedLift Sum.inl_injective hh) (by omega) hg

omit [Fintype γ] in
theorem sizedCondition_10 {ι : Type} (hw : 4 ≤ w) (hA : ∀ l, SizedImpl g g (𝒮.A l)) (hg : g + g ≤ w ^ 2)
    (hι : card (σ ⊕ Fin r) ≤ w) (l : σ ⊕ Fin r) : SizedCondition_2 w 5 (polynomialMvPolynomial_7 (ι := ι) 𝒮 l) := by
  have h := sumMemProd_4 (fun l' => LocLocalTensorTensorData.lift (π := γ ⊕ ι) (s := s) Sum.inl (𝒮.A l'))
    (fun l' => sizedConditionLift (sizedInProof (hA l') le_rfl (by omega)) hg) (fun _ => 1) (Finset.univ.erase l)
  simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one] at h
  exact sizedCondition_7 hw h ((Finset.card_erase_le).trans (by rw [Finset.card_univ]; exact hι))

omit [Fintype γ] [DecidableEq σ] in
theorem sizedCondition_9 {ι : Type} (hw : 4 ≤ w) (hW : SizedImpl g g 𝒮.W) (hB : SizedImpl g g 𝒮.B)
    (hA : ∀ l, SizedImpl g g (𝒮.A l)) (hg : g + g ≤ w ^ 2) (hι : card (σ ⊕ Fin r) ≤ w) :
    SizedCondition_2 w 6 (valuationEqSubring (ι := ι) 𝒮) := by
  have hW' := sizedConditionLift (ι := ι) (sizedDerivative hW) hg
  have hB' := sizedConditionLift (ι := ι) (sizedInProof hB le_rfl (by omega)) hg
  have h := sumMemProd_4 (fun l => LocLocalTensorTensorData.lift (π := γ ⊕ ι) (s := s) Sum.inl (𝒮.A l))
    (fun l => sizedConditionLift (sizedInProof (hA l) le_rfl (by omega)) hg) (fun _ => 1) Finset.univ
  simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
  exact sizedCondition_4 hw (sizedCondition_3 hw (by norm_num) (sizedCondition_4 hw hW' hB')) (sizedCondition_7 hw h hι)

theorem sizedCondition_8 {ι : Type} (hw : 4 ≤ w) (hW : SizedImpl g g 𝒮.W) (hB : SizedImpl g g 𝒮.B)
    (hA : ∀ l, SizedImpl g g (𝒮.A l)) (hg : 9 * (g + 1) + 5 + (card γ + s) ≤ w ^ 2) (hι : card (σ ⊕ Fin r) ≤ w)
    (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (hZImpl : ∀ k, Bounded (g + 1) (Z k)) (l : σ ⊕ Fin r) :
    SizedCondition_2 w 6 (polynomialMvPolynomial_78 𝒮 Z l) := by
  have h := LocLocalTensorTensorData.sizedCard 𝒮 Sum.inl_injective hZImpl (sizedInProof hW (by omega) (by omega))
    (sizedInProof hB (by omega) (by omega)) l (sizedInProof (hA l) (by omega) (by omega))
  have h2 : SizedCondition_2 w 2 (LocLocalTensorTensorData.polynomialMvPolynomial_24 𝒮 Sum.inl Z l) := sizedCondition_5 h (by omega) hg
  exact sizedCondition_4 hw (sizedCondition_3 hw (by norm_num) h2) (sizedCondition_10 𝒮 hw hA (by omega) hι l)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem sizedCondition_2 {τ : Type} {m e : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial (MvPolynomial τ ℤ)))
    (a c : Fin m → Polynomial (MvPolynomial τ ℤ)) (α : Polynomial (MvPolynomial τ ℤ))
    (hM : ∀ i j, SizedCondition_2 w e (M i j)) (ha : ∀ i, SizedCondition_2 w e (a i)) (hc : ∀ j, SizedCondition_2 w e (c j))
    (hα : SizedCondition_2 w e α) : ∀ i j, SizedCondition_2 w e (DetFromBlocksInvOfEqNonsingInvTheory.matrixInProof_663 M a c α i j) := by
  rintro (i | i) (j | j)
  · exact hM i j
  · exact hc i
  · exact ha j
  · exact hα

omit [Fintype γ] in
theorem boundedDegreeMvPolynomial_87 {ι : Type} (j : Fin s) (k : γ ⊕ Fin s) :
    Bounded (g + 1) (mvPolynomialInProof_962 (γ := γ) (ι := ι) j k) := by
  rcases k with k | k
  · exact boundedDegree_15 (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 0) (Nat.zero_le _)
  · by_cases h : k = j
    · subst h
      simpa [mvPolynomialInProof_962] using boundedDegree_15 (Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl.ArithmeticExplicitInequalities_2.boundedDegreeMvPolynomial_2) (Nat.zero_le (g + 1))
    · simpa [mvPolynomialInProof_962, h] using MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 (σ := (γ ⊕ ι) ⊕ Fin s) (g + 1)

omit [Fintype γ] [DecidableEq σ] in
theorem boundedDegreeMvPolynomial_111 {n : ℕ} (b : Fin (card σ)) (k : γ ⊕ Fin s) :
    Bounded (g + 1) (mvPolynomialInProof_786 (s := s) (r := r) n b k) := by
  rcases k with k | k
  · exact boundedDegree_15 (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _) (by omega)
  · exact MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 _

theorem detHcard {n : ℕ} (hw : 4 ≤ w)
    (hdetImpl : ∀ I', SizedCondition_2 w 10 (matrixPolynomial_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I').det) (hn : n ≤ w)
    (hcard : card ((Fin s → σ ⊕ Fin r) → Fin (n + 1)) ≤ 2 ^ (w ^ 2)) (b : Fin (card σ))
    (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n) : SizedCondition_2 w 15 (polynomialMvPolynomial_84 𝒮 b I l k) := by
  refine sizedConditionMembership hw (by norm_num) _ _
    ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]; exact hcard)) fun m hm => ?_
  have hm' := (Finset.mem_filter.mp hm).2
  have h := succPowSucc_17 (sumMemProd_4 (fun I' => (matrixPolynomial_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I').det) hdetImpl
    (fun I' => (m I' : ℕ)) Finset.univ) (hdetImpl I) (n - ∑ I', (m I' : ℕ))
  rw [Nat.add_sub_cancel' hm'] at h
  have hC : SizedCondition_2 w 13 (Polynomial.C (X (Sum.inl (Sum.inr (Sum.inr (Sum.inl (b, I, l, k, m))))) :
      MvPolynomial ((γ ⊕ CardCarrier_3 γ σ s r n) ⊕ Fin s) ℤ)) :=
    sizedCondition_5 (sizedPolynomial (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _)) (Nat.zero_le _) (oneLePow_33 hw 13)
  exact sizedCondition_4 hw hC (sizedCondition_7 hw h hn)

theorem sizedConditionMatrixPolynomial {n : ℕ} (hw : 4 ≤ w) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r)
    (hN : SizedCondition_2 w 10 (polynomialMvPolynomial_82 𝒮 (mvPolynomialInProof_786 (s := s) (r := r) n b) I l))
    (hm : SizedCondition_2 w 10 (matrixPolynomial_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I).det)
    (hH : ∀ k : Fin n, SizedCondition_2 w 15 (polynomialMvPolynomial_84 𝒮 b I l k)) (hD : SizedCondition_2 w 11 (polynomialMvPolynomial_75 𝒮 n I)) (hn : n ≤ w) :
    SizedCondition_2 w 19 (polynomialMvPolynomial_67 𝒮 n b I l) := by
  unfold polynomialMvPolynomial_67
  have h1 := sizedCondition_4 hw (sizedCondition hw hN hn) (sizedCondition hw hm hn)
  have h2 : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      SizedCondition_2 w 17 (polynomialMvPolynomial_84 𝒮 b I l k * polynomialMvPolynomial_82 𝒮 (mvPolynomialInProof_786 n b) I l ^ (k : ℕ) * polynomialMvPolynomial_75 𝒮 n I ^ (n - k)) := by
    intro k _
    exact sizedCondition_4 hw (sizedCondition_4 hw (hH k)
      (sizedCondition_3 hw (by norm_num) (sizedCondition hw hN (k.2.le.trans hn))))
      (sizedCondition_3 hw (by norm_num) (sizedCondition hw hD ((Nat.sub_le _ _).trans hn)))
  have hcard : (Finset.univ : Finset (Fin n)).card ≤ 2 ^ (w ^ 2) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hn.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) w)))
  exact sizedCondition_6 hw (sizedCondition_3 hw (by norm_num) h1) (sizedConditionMembership hw (by norm_num) _ _ hcard h2)

end Bounds

end IsUnitIffNatAbsEqCardUniqueTheory

open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.Variants.Toolkit.ParameterDependence.SmulModByMonicModByMonicHomApplyTheory IsUnitIffNatAbsEqCardUniqueTheory
open Fintype (card)

theorem cardPos_7 : MvPolynomialCardCondition_28 := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS b I l
  set w := a + g + 4 with starInProof_8
  have hw : 4 ≤ w := by omega
  have hσ : 0 < card σ := Fin.pos b
  have hN : card σ + r + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have hι : card (σ ⊕ Fin r) ≤ w := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hMulMemAdjoin : s ≤ w := by omega
  have hLe_49 : n ≤ w := by omega
  have hγ : card γ ≤ g := hS.1
  have hg2 : 9 * (g + 1) + 5 + (card γ + s) ≤ w ^ 2 := by nlinarith
  have hV : card (Fin s → σ ⊕ Fin r) ≤ w := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    calc (card σ + r) ^ s ≤ (card σ + r + 1) ^ (card σ + 1) :=
          (Nat.pow_le_pow_left (Nat.le_succ _) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ w := by omega
  have hcard : card ((Fin s → σ ⊕ Fin r) → Fin (n + 1)) ≤ 2 ^ (w ^ 2) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    calc (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ (2 ^ w) ^ w :=
          (Nat.pow_le_pow_left ((by omega : n + 1 ≤ w).trans Nat.lt_two_pow_self.le) _).trans
            (Nat.pow_le_pow_right (Nat.one_le_two_pow) hV)
      _ = 2 ^ (w ^ 2) := by rw [← pow_mul, sq]
  have hfin : w ^ 19 ≤ G g := by
    have hf := hG.2 g
    unfold arithmeticInProof at hf
    calc w ^ 19 ≤ ((a + g + 2) ^ 2) ^ 19 := Nat.pow_le_pow_left (by nlinarith) 19
      _ = (a + g + 2) ^ 38 := by rw [← pow_mul]
      _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ ≤ G g := hf
  have hW : SizedImpl g g 𝒮.W := hS.2.1
  have hB : SizedImpl g g 𝒮.B := hS.2.2.1
  have hA : ∀ l, SizedImpl g g (𝒮.A l) := hS.2.2.2.1
  have hSupportedEqSubalgebra := sizedCondition_9 (ι := CardCarrier_3 γ σ s r n) 𝒮 hw hW hB hA (by omega) hι
  have hT : ∀ j l', SizedCondition_2 w 6 (polynomialMvPolynomial_78 𝒮 (mvPolynomialInProof_962 (ι := CardCarrier_3 γ σ s r n) j) l') := fun j l' =>
    sizedCondition_8 𝒮 hw hW hB hA hg2 hι _ (fun k => boundedDegreeMvPolynomial_87 j k) l'
  have hL : ∀ l', SizedCondition_2 w 6 (polynomialMvPolynomial_78 𝒮 (mvPolynomialInProof_786 (s := s) (r := r) n b) l') := fun l' =>
    sizedCondition_8 𝒮 hw hW hB hA hg2 hι _ (fun k => boundedDegreeMvPolynomial_111 (r := r) b k) l'
  have hdetImpl : ∀ I', SizedCondition_2 w 10 (matrixPolynomial_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I').det := fun I' =>
    sizedConditionDet hw (by norm_num) (by rw [Fintype.card_fin]; exact hMulMemAdjoin) _ fun j i => hT j (I' i)
  have hMulIdentityEqSqrt : SizedCondition_2 w 10 (polynomialMvPolynomial_82 𝒮 (mvPolynomialInProof_786 (s := s) (r := r) n b) I l) :=
    sizedConditionDet hw (by norm_num) (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]; omega) _
      (sizedCondition_2 _ _ _ _ (fun j i => hT j (I i)) (fun i => hL (I i)) (fun j => hT j l) (hL l))
  have hDs : SizedCondition_2 w 11 (polynomialMvPolynomial_75 𝒮 n I) :=
    sizedCondition_4 hw (sizedCondition_3 hw (by norm_num) hSupportedEqSubalgebra) (hdetImpl I)
  have hPs := sizedConditionMatrixPolynomial 𝒮 hw b I l hMulIdentityEqSqrt (hdetImpl I) (detHcard 𝒮 hw hdetImpl hLe_49 hcard b I l) hDs hLe_49
  refine ⟨polynomialMvPolynomial_75 𝒮 n I, polynomialMvPolynomial_67 𝒮 n b I l, ?_, ?_, ?_⟩
  · have h11Impl : w ^ 11 ≤ w ^ 19 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact sizedInProof hDs (h11Impl.trans hfin) (h11Impl.trans hfin)
  · exact sizedInProof hPs hfin hfin
  intro S _ S' _ _ c u t ϑ
  dsimp only
  have hpc : (algebraMap S S' ∘ Sum.elim c u) ∘ Sum.inl = algebraMap S S' ∘ c := rfl
  have hRegularIff : evalDerivation (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → (𝒮.RegularImpl (algebraMap S S' ∘ c) t ϑ ↔
      evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (valuationEqSubring (ι := CardCarrier_3 γ σ s r n) 𝒮) ≠ 0) := fun hPolynomialGtAlgebraMap => by
    rw [inlPolynomial, hpc]
    exact regularIffCoeff 𝒮 t ϑ _ l hPolynomialGtAlgebraMap
  have hDv : evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (polynomialMvPolynomial_75 𝒮 n I) =
      evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (valuationEqSubring (ι := CardCarrier_3 γ σ s r n) 𝒮) *
        evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (matrixPolynomial_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I).det :=
    Polynomial.eval₂_mul _ _
  constructor
  · intro mainInProof_2 hPolynomialGtAlgebraMap hD
    rw [hDv] at hD
    have hΔ := left_ne_zero_of_mul hD
    have hmI := right_ne_zero_of_mul hD
    rw [matrixPolynomialDet 𝒮 _ t ϑ I hΔ] at hmI
    have hminImpl : 𝒮.adjugateEqPerm (algebraMap S S' ∘ c) t ϑ I ≠ 0 := right_ne_zero_of_mul hmI
    have hreg := (hRegularIff hPolynomialGtAlgebraMap).mpr hΔ
    obtain ⟨y, hy⟩ := DetFromBlocksInvOfEqNonsingInvTheory.aevalIdentity_30 (Matrix.of fun j i =>
      𝒮.valuationIdentity_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)) hminImpl
      (fun i => 𝒮.valuationIdentity_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ cardInProof_32 u b) 0) (I i))
    have hvImpl : ∀ j, 𝒮.valuationIdentity_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ cardInProof_32 u b) y) (I j) = 0 :=
      fun j => by rw [LocLocalTensorTensorData.valuationIdentityIdentity_13]; exact hy j
    rw [algebraMapValuationIdentity 𝒮 c u t ϑ b I l hΔ hminImpl y hvImpl, mainInProof_2 hreg y hminImpl hvImpl, mul_zero]
  · intro mainInProof hreg y hminImpl hvImpl
    have hΔ := (hRegularIff hreg.1).mp hreg
    have hm0 : evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (matrixPolynomial_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I).det ≠ 0 := by
      rw [matrixPolynomialDet 𝒮 _ t ϑ I hΔ]
      exact mul_ne_zero (pow_ne_zero _ hΔ) hminImpl
    have hP := mainInProof hreg.1 (by rw [hDv]; exact mul_ne_zero hΔ hm0)
    rw [algebraMapValuationIdentity 𝒮 c u t ϑ b I l hΔ hminImpl y hvImpl] at hP
    refine (mul_eq_zero.mp hP).resolve_left ?_
    rw [hDv]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hΔ hm0)) (pow_ne_zero _ hm0)

end Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
