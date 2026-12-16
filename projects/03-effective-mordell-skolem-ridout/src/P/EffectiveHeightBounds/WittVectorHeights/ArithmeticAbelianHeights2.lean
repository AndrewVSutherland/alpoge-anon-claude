module
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition
public import P.EffectiveHeightBounds.WittVectorHeights.Aeval

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial depthInProof

section CoeffCondition

def arithmeticAbelianHeights_37 (u : ℕ) : ℕ := (u + 2) ^ (2 * u + 2)

def arithmeticAbelianHeights_326 (M k : ℕ) : ℕ := arithmeticAbelianHeights_37^[k] M

private theorem powBoundInProof_1020 {u e : ℕ} (he : e ≤ 2 * u + 2) : (u + 2) ^ e ≤ arithmeticAbelianHeights_37 u :=
  Nat.pow_le_pow_right (by omega) he

private theorem uBound_5 (u : ℕ) : u ≤ arithmeticAbelianHeights_37 u :=
  le_trans (by rw [pow_one]; omega) (powBoundInProof_1020 (u := u) (e := 1) (by omega))

private theorem mIdentity_53 (M : ℕ) : arithmeticAbelianHeights_326 M 0 = M := rfl

private theorem addIdentity_911 (M k : ℕ) : arithmeticAbelianHeights_326 M (k + 1) = arithmeticAbelianHeights_37 (arithmeticAbelianHeights_326 M k) :=
  Function.iterate_succ_apply' arithmeticAbelianHeights_37 k M

private theorem monotoneNatOfLeSuccAddIdentityLe (M : ℕ) {k k' : ℕ} (h : k ≤ k') : arithmeticAbelianHeights_326 M k ≤ arithmeticAbelianHeights_326 M k' :=
  (monotone_nat_of_le_succ fun j => by rw [addIdentity_911]; exact uBound_5 _) h

private theorem mBound_33 (M k : ℕ) : M ≤ arithmeticAbelianHeights_326 M k :=
  monotoneNatOfLeSuccAddIdentityLe M (Nat.zero_le k)

private theorem addBound_749 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s + t ≤ arithmeticAbelianHeights_37 u :=
  le_trans (by nlinarith) (powBoundInProof_1020 (u := u) (e := 2) (by omega))

private theorem addBound_451 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) :
    (s + 1) * (t + 1) ≤ arithmeticAbelianHeights_37 u :=
  le_trans (by nlinarith [Nat.mul_le_mul hs ht]) (powBoundInProof_1020 (u := u) (e := 2) (by omega))

private theorem mulBoundInProof_283 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s * t ≤ arithmeticAbelianHeights_37 u :=
  le_trans (by nlinarith) (addBound_451 hs ht)

private theorem powBoundInProof_1139 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s ^ t ≤ arithmeticAbelianHeights_37 u :=
  (Nat.pow_le_pow_left (by omega) t).trans (powBoundInProof_1020 (by omega))

private theorem powBoundInProof_1689 {s t r u : ℕ} (hs : s ≤ u) (ht : t ≤ u) (hr : r ≤ u) :
    s * (t + 1) ^ r ≤ arithmeticAbelianHeights_37 u :=
  calc s * (t + 1) ^ r ≤ (u + 2) * (u + 2) ^ u :=
        Nat.mul_le_mul (by omega)
          ((Nat.pow_le_pow_left (by omega) r).trans (Nat.pow_le_pow_right (by omega) hr))
    _ = (u + 2) ^ (u + 1) := by ring
    _ ≤ arithmeticAbelianHeights_37 u := powBoundInProof_1020 (by omega)

private theorem factorialBound_53 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) :
    t.factorial * s ^ t ≤ arithmeticAbelianHeights_37 u :=
  calc t.factorial * s ^ t ≤ (u + 2) ^ u * (u + 2) ^ u :=
        Nat.mul_le_mul ((Nat.factorial_le_pow t).trans ((Nat.pow_le_pow_left (by omega) t).trans
          (Nat.pow_le_pow_right (by omega) ht)))
          ((Nat.pow_le_pow_left (by omega) t).trans (Nat.pow_le_pow_right (by omega) ht))
    _ = (u + 2) ^ (2 * u) := by ring
    _ ≤ arithmeticAbelianHeights_37 u := powBoundInProof_1020 (by omega)

private theorem primrecInProof_51 : Primrec arithmeticAbelianHeights_37 := by
  have hpowImpl : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact (hpowImpl.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 2))).of_eq fun u => rfl

private theorem primrecInProof_86 (k : ℕ) : Primrec (arithmeticAbelianHeights_37^[k]) := by
  induction k with
  | zero => rw [Function.iterate_zero]; exact Primrec.id
  | succ k ih => rw [Function.iterate_succ']; exact primrecInProof_51.comp ih

end CoeffCondition

section hdInProof_7

variable {σ : Type*} {M k : ℕ}

private def ArithmeticAbelianHeightsCondition_434 (M k : ℕ) (p : MvPolynomial σ ℤ) : Prop :=
  TotalDegreeSupportCoeffCondition (arithmeticAbelianHeights_326 M k) (arithmeticAbelianHeights_326 M k) p

private def ArithmeticAbelianHeightsCondition_436 (M k : ℕ) (P : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  NatDegreeCoeffCondition_18 (arithmeticAbelianHeights_326 M k) (arithmeticAbelianHeights_326 M k) P

private theorem ArithmeticAbelianHeightsCondition_434.mono {p : MvPolynomial σ ℤ} (h : ArithmeticAbelianHeightsCondition_434 M k p) {k' : ℕ} (hk : k ≤ k') :
    ArithmeticAbelianHeightsCondition_434 M k' p :=
  TotalDegreeSupportCoeffCondition.mono h (monotoneNatOfLeSuccAddIdentityLe M hk) (monotoneNatOfLeSuccAddIdentityLe M hk)

private theorem ArithmeticAbelianHeightsCondition_436.mono {P : Polynomial (MvPolynomial σ ℤ)} (h : ArithmeticAbelianHeightsCondition_436 M k P) {k' : ℕ}
    (hk : k ≤ k') : ArithmeticAbelianHeightsCondition_436 M k' P :=
  NatDegreeCoeffCondition_18.mono h (monotoneNatOfLeSuccAddIdentityLe M hk) (monotoneNatOfLeSuccAddIdentityLe M hk)

private theorem ArithmeticAbelianHeightsCondition_434.X (hM : 2 ≤ M) (i : σ) : ArithmeticAbelianHeightsCondition_434 M 0 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (TotalDegreeSupportCoeffCondition.X i).mono (by rw [mIdentity_53]; omega) (by rw [mIdentity_53]; omega)

private theorem ArithmeticAbelianHeightsCondition_434.ackMembership (hM : 2 ≤ M) : ArithmeticAbelianHeightsCondition_434 M k (1 : MvPolynomial σ ℤ) :=
  (TotalDegreeSupportCoeffCondition.ackMembership _).mono le_rfl ((by omega : 1 ≤ M).trans (mBound_33 M k))

private theorem ArithmeticAbelianHeightsCondition_434.add {p q : MvPolynomial σ ℤ} (hp : ArithmeticAbelianHeightsCondition_434 M k p) (hq : ArithmeticAbelianHeightsCondition_434 M k q) :
    ArithmeticAbelianHeightsCondition_434 M (k + 1) (p + q) := by
  unfold ArithmeticAbelianHeightsCondition_434 at *; rw [addIdentity_911]
  exact (hp.add hq).mono (max_le (uBound_5 _) (uBound_5 _)) (addBound_749 le_rfl le_rfl)

private theorem ArithmeticAbelianHeightsCondition_434.intermediateFieldGt {p q : MvPolynomial σ ℤ} (hp : ArithmeticAbelianHeightsCondition_434 M k p) (hq : ArithmeticAbelianHeightsCondition_434 M k q) :
    ArithmeticAbelianHeightsCondition_434 M (k + 1) (p - q) := by
  unfold ArithmeticAbelianHeightsCondition_434 at *; rw [addIdentity_911]
  exact (hp.intermediateFieldGt hq).mono (max_le (uBound_5 _) (uBound_5 _)) (addBound_749 le_rfl le_rfl)

private theorem ArithmeticAbelianHeightsCondition_434.mul {p q : MvPolynomial σ ℤ} (hp : ArithmeticAbelianHeightsCondition_434 M k p) (hq : ArithmeticAbelianHeightsCondition_434 M k q) :
    ArithmeticAbelianHeightsCondition_434 M (k + 1) (p * q) := by
  unfold ArithmeticAbelianHeightsCondition_434 at *; rw [addIdentity_911]
  exact (hp.mul hq).mono (addBound_749 le_rfl le_rfl) (mulBoundInProof_283 le_rfl le_rfl)

private theorem ArithmeticAbelianHeightsCondition_434.pow {p : MvPolynomial σ ℤ} (hp : ArithmeticAbelianHeightsCondition_434 M k p) {n : ℕ}
    (hn : n ≤ arithmeticAbelianHeights_326 M k) : ArithmeticAbelianHeightsCondition_434 M (k + 1) (p ^ n) := by
  unfold ArithmeticAbelianHeightsCondition_434 at *; rw [addIdentity_911]
  exact (hp.pow n).mono (mulBoundInProof_283 hn le_rfl) (powBoundInProof_1139 le_rfl hn)

private theorem ArithmeticAbelianHeightsCondition_434.inlMemInr {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hs : s.card ≤ arithmeticAbelianHeights_326 M k) (h : ∀ i ∈ s, ArithmeticAbelianHeightsCondition_434 M k (f i)) :
    ArithmeticAbelianHeightsCondition_434 M (k + 1) (∏ i ∈ s, f i) := by
  unfold ArithmeticAbelianHeightsCondition_434 at *; rw [addIdentity_911]
  exact (TotalDegreeSupportCoeffCondition.inlMemInr s f h).mono (mulBoundInProof_283 hs le_rfl) (powBoundInProof_1139 le_rfl hs)

private theorem ArithmeticAbelianHeightsCondition_434.det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n (MvPolynomial σ ℤ))
    (hn : Fintype.card n ≤ arithmeticAbelianHeights_326 M k) (h : ∀ i j, ArithmeticAbelianHeightsCondition_434 M k (A i j)) :
    ArithmeticAbelianHeightsCondition_434 M (k + 1) A.det := by
  unfold ArithmeticAbelianHeightsCondition_434 at *; rw [addIdentity_911]
  exact (TotalDegreeSupportCoeffCondition.det A h).mono (mulBoundInProof_283 hn le_rfl)
    (factorialBound_53 le_rfl hn)

private theorem ArithmeticAbelianHeightsCondition_434.mvPolynomialInProof_109 {ι : Type} (T : ι → Prop) [DecidablePred T] (n : ι)
    {E : MvPolynomial ι ℤ} (h : ArithmeticAbelianHeightsCondition_434 M k E) : ArithmeticAbelianHeightsCondition_434 M (k + 1) (mvPolynomialInProof_109 T n E) := by
  unfold ArithmeticAbelianHeightsCondition_434 at *; rw [addIdentity_911]
  exact (h.mvPolynomialInProof_109 T n).mono (by rw [two_mul]; exact addBound_749 le_rfl le_rfl) (uBound_5 _)

private theorem ArithmeticAbelianHeightsCondition_434.mvPolynomialInProof_294 {ι : Type} (T : ι → Prop) [DecidablePred T] (n : ι) {K : ℕ}
    {E : MvPolynomial ι ℤ} (h : ArithmeticAbelianHeightsCondition_434 M k E) (hK : K ≤ arithmeticAbelianHeights_326 M k) :
    ArithmeticAbelianHeightsCondition_434 M (k + 1) (mvPolynomialInProof_294 T n K E) := by
  unfold ArithmeticAbelianHeightsCondition_434 at *; rw [addIdentity_911]
  exact (h.mvPolynomialInProof_294 T n K).mono (addBound_749 le_rfl hK) (uBound_5 _)

private theorem ArithmeticAbelianHeightsCondition_436.coeff {P : Polynomial (MvPolynomial σ ℤ)} (h : ArithmeticAbelianHeightsCondition_436 M k P) (n : ℕ) :
    ArithmeticAbelianHeightsCondition_434 M k (P.coeff n) :=
  NatDegreeCoeffCondition_18.coeff h n

private theorem ArithmeticAbelianHeightsCondition_436.C {p : MvPolynomial σ ℤ} (h : ArithmeticAbelianHeightsCondition_434 M k p) : ArithmeticAbelianHeightsCondition_436 M k (Polynomial.C p) :=
  NatDegreeCoeffCondition_18.C h

private theorem ArithmeticAbelianHeightsCondition_436.X (hM : 2 ≤ M) : ArithmeticAbelianHeightsCondition_436 M k (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) :=
  NatDegreeCoeffCondition_18.X.mono ((by omega : 1 ≤ M).trans (mBound_33 M k))
    ((by omega : 1 ≤ M).trans (mBound_33 M k))

private theorem ArithmeticAbelianHeightsCondition_436.polynomialMvPolynomial_16 (hM : 2 ≤ M) {n : ℕ} (hn : n ≤ arithmeticAbelianHeights_326 M k) :
    ArithmeticAbelianHeightsCondition_436 M k (Polynomial.X ^ n : Polynomial (MvPolynomial σ ℤ)) :=
  (NatDegreeCoeffCondition_18.X.pow n).mono (by rw [mul_one]; exact hn)
    (by rw [one_pow]; exact (by omega : 1 ≤ M).trans (mBound_33 M k))

private theorem ArithmeticAbelianHeightsCondition_436.add {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : ArithmeticAbelianHeightsCondition_436 M k P)
    (hQ : ArithmeticAbelianHeightsCondition_436 M k Q) : ArithmeticAbelianHeightsCondition_436 M (k + 1) (P + Q) := by
  unfold ArithmeticAbelianHeightsCondition_436 at *; rw [addIdentity_911]
  exact (hP.add hQ).mono (max_le (uBound_5 _) (uBound_5 _)) (addBound_749 le_rfl le_rfl)

private theorem ArithmeticAbelianHeightsCondition_436.intermediateFieldGt {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : ArithmeticAbelianHeightsCondition_436 M k P)
    (hQ : ArithmeticAbelianHeightsCondition_436 M k Q) : ArithmeticAbelianHeightsCondition_436 M (k + 1) (P - Q) := by
  unfold ArithmeticAbelianHeightsCondition_436 at *; rw [addIdentity_911]
  exact (hP.intermediateFieldGt hQ).mono (max_le (uBound_5 _) (uBound_5 _)) (addBound_749 le_rfl le_rfl)

private theorem ArithmeticAbelianHeightsCondition_436.mul {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : ArithmeticAbelianHeightsCondition_436 M k P)
    (hQ : ArithmeticAbelianHeightsCondition_436 M k Q) : ArithmeticAbelianHeightsCondition_436 M (k + 1) (P * Q) := by
  unfold ArithmeticAbelianHeightsCondition_436 at *; rw [addIdentity_911]
  exact (hP.mul hQ).mono (addBound_749 le_rfl le_rfl) (mulBoundInProof_283 le_rfl le_rfl)

private theorem ArithmeticAbelianHeightsCondition_436.pow {P : Polynomial (MvPolynomial σ ℤ)} (hP : ArithmeticAbelianHeightsCondition_436 M k P) {n : ℕ}
    (hn : n ≤ arithmeticAbelianHeights_326 M k) : ArithmeticAbelianHeightsCondition_436 M (k + 1) (P ^ n) := by
  unfold ArithmeticAbelianHeightsCondition_436 at *; rw [addIdentity_911]
  exact (hP.pow n).mono (mulBoundInProof_283 hn le_rfl) (powBoundInProof_1139 le_rfl hn)

private theorem ArithmeticAbelianHeightsCondition_436.mprInProof {ι : Type*} (s : Finset ι) (f : ι → Polynomial (MvPolynomial σ ℤ))
    (hs : s.card ≤ arithmeticAbelianHeights_326 M k) (h : ∀ i ∈ s, ArithmeticAbelianHeightsCondition_436 M k (f i)) :
    ArithmeticAbelianHeightsCondition_436 M (k + 1) (∑ i ∈ s, f i) := by
  unfold ArithmeticAbelianHeightsCondition_436 at *; rw [addIdentity_911]
  exact (NatDegreeCoeffCondition_18.mprInProof s f h).mono (uBound_5 _) (mulBoundInProof_283 hs le_rfl)

private theorem ArithmeticAbelianHeightsCondition_436.derivPowerSeries {P : Polynomial (MvPolynomial σ ℤ)} (hP : ArithmeticAbelianHeightsCondition_436 M k P) :
    ArithmeticAbelianHeightsCondition_436 M (k + 1) (Polynomial.derivative P) := by
  unfold ArithmeticAbelianHeightsCondition_436 at *; rw [addIdentity_911]
  exact hP.derivPowerSeries.mono (uBound_5 _) (mulBoundInProof_283 le_rfl le_rfl)

private theorem ArithmeticAbelianHeightsCondition_436.comp {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : ArithmeticAbelianHeightsCondition_436 M k P)
    (hQ : ArithmeticAbelianHeightsCondition_436 M k Q) : ArithmeticAbelianHeightsCondition_436 M (k + 1) (P.comp Q) := by
  unfold ArithmeticAbelianHeightsCondition_436 at *; rw [addIdentity_911]
  exact (hP.comp hQ).mono (le_trans (by nlinarith) (addBound_451 le_rfl le_rfl))
    (powBoundInProof_1689 le_rfl le_rfl le_rfl)

private theorem ArithmeticAbelianHeightsCondition_436.divModByMonicUnique {P c : Polynomial (MvPolynomial σ ℤ)} (hc : c.Monic)
    (hcs : ArithmeticAbelianHeightsCondition_436 M k c) (hP : ArithmeticAbelianHeightsCondition_436 M k P) : ArithmeticAbelianHeightsCondition_436 M (k + 1) (P %ₘ c) := by
  unfold ArithmeticAbelianHeightsCondition_436 at *; rw [addIdentity_911]
  exact (NatDegreeCoeffCondition_18.divModByMonicUnique hc hcs hP).mono (addBound_451 le_rfl le_rfl)
    (powBoundInProof_1689 le_rfl le_rfl le_rfl)

private theorem ArithmeticAbelianHeightsCondition_436.aeval {τ : Type*} [Finite τ] {G : MvPolynomial τ ℤ}
    {x : τ → Polynomial (MvPolynomial σ ℤ)} (hG : ArithmeticAbelianHeightsCondition_434 M k G) (hx : ∀ v, ArithmeticAbelianHeightsCondition_436 M k (x v)) :
    ArithmeticAbelianHeightsCondition_436 M (k + 1) (MvPolynomial.aeval x G) := by
  have := Fintype.ofFinite τ
  unfold ArithmeticAbelianHeightsCondition_436 ArithmeticAbelianHeightsCondition_434 at *; rw [addIdentity_911]
  exact (NatDegreeCoeffCondition_18.aeval G x hx).mono (mulBoundInProof_283 hG.1 le_rfl)
    (powBoundInProof_1689 hG.2 le_rfl hG.1)

private theorem ArithmeticAbelianHeightsCondition_434.normLeEval {p : MvPolynomial σ ℤ} (h : ArithmeticAbelianHeightsCondition_434 M k p) :
    p.totalDegree ≤ arithmeticAbelianHeights_326 M k ∧ ∀ m, |p.coeff m| ≤ (arithmeticAbelianHeights_326 M k : ℤ) :=
  ⟨h.1, fun m => TotalDegreeSupportCoeffCondition.coeffLeB h m⟩

end hdInProof_7

section Elements

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem polynomialInProof_86 {σ : Type*} {n : ℕ} (hn : n ≤ M)
    (v : Fin n → MvPolynomial σ ℤ) (hvImpl : ∀ i, ArithmeticAbelianHeightsCondition_434 M 0 (v i)) :
    ArithmeticAbelianHeightsCondition_436 M 1 (∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)) := by
  refine ArithmeticAbelianHeightsCondition_436.mprInProof _ _ (by rw [Finset.card_univ, Fintype.card_fin, mIdentity_53]; exact hn)
    fun i _ => ?_
  exact (NatDegreeCoeffCondition_18.maxPolynomial (hvImpl i) i).mono
    (max_le le_rfl (by rw [mIdentity_53]; have := i.2; omega)) le_rfl

private theorem polynomialHdGt (hM : 2 ≤ M) (hd' : d' ≤ M) (f : Fin d' → depthInProof 𝒞 d₀ d') :
    ArithmeticAbelianHeightsCondition_436 M 1 (polynomialMvPolynomial_21 fun k => (X (f k) : mvPolynomialInProof_47 𝒞 d₀ d')) :=
  polynomialInProof_86 hd' _ fun _ => ArithmeticAbelianHeightsCondition_434.X hM _

private theorem monoPolynomial (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (c : Bool) :
    ArithmeticAbelianHeightsCondition_436 M 2 (polynomialMvPolynomial_18 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) :=
  ((ArithmeticAbelianHeightsCondition_436.polynomialMvPolynomial_16 hM (by rw [mIdentity_53]; exact hd₀)).mono (by norm_num)).add
    (polynomialInProof_86 hd₀ _ fun _ => ArithmeticAbelianHeightsCondition_434.X hM _)

private theorem hdMono (hM : 2 ≤ M) (hd' : d' ≤ M) (c : Bool) :
    ArithmeticAbelianHeightsCondition_436 M 2 (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) :=
  ((ArithmeticAbelianHeightsCondition_436.polynomialMvPolynomial_16 hM (by rw [mIdentity_53]; exact hd')).mono (by norm_num)).add
    (polynomialInProof_86 hd' _ fun _ => ArithmeticAbelianHeightsCondition_434.X hM _)

private theorem monicPolynomial (c : Bool) : (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem cardUnivCardFinGt (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (c : Bool)
    (f : Fin d₀ → depthInProof 𝒞 d₀ d') :
    ArithmeticAbelianHeightsCondition_436 M 4 (polynomialMvPolynomial_25 c fun k => (X (f k) : mvPolynomialInProof_47 𝒞 d₀ d')) := by
  refine ArithmeticAbelianHeightsCondition_436.mprInProof _ _ ?_ fun k _ => ?_
  · rw [Finset.card_univ, Fintype.card_fin]; exact hd₀.trans (mBound_33 M 3)
  · exact ((ArithmeticAbelianHeightsCondition_436.C (ArithmeticAbelianHeightsCondition_434.X hM _)).mono (by norm_num)).mul
      ((polynomialHdGt hM hd' _).pow ((le_of_lt k.2).trans (hd₀.trans (mBound_33 M 1))))

private theorem frameInProof_84 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (c : Bool)
    (v : 𝒞.θ ⊕ 𝒞.η) : ArithmeticAbelianHeightsCondition_436 M 4 (frameInProof_15 (d₀ := d₀) (d' := d') c v) := by
  rcases v with a | j
  · exact cardUnivCardFinGt hM hd₀ hd' c _
  · exact (polynomialHdGt hM hd' _).mono (by norm_num)

private theorem monicPolynomialHdMono (hM : 2 ≤ M) (hd' : d' ≤ M) {k : ℕ} (hk : 2 ≤ k) (c : Bool)
    {h : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d')} (hh : ArithmeticAbelianHeightsCondition_436 M k h) (i : Fin d') :
    ArithmeticAbelianHeightsCondition_434 M (k + 1) (mvPolynomialInProof_132 c h i) :=
  (ArithmeticAbelianHeightsCondition_436.divModByMonicUnique (monicPolynomial c) ((hdMono hM hd' c).mono hk) hh).coeff i

private theorem mvPolynomialInProof_945 {k : ℕ} {E : mvPolynomialInProof_47 𝒞 d₀ d'} (hE : ArithmeticAbelianHeightsCondition_434 M k E) :
    ArithmeticAbelianHeightsCondition_434 M (k + 3) (mvPolynomialInProof_59 E) :=
  ((hE.mvPolynomialInProof_109 _ _).mvPolynomialInProof_109 _ _).mvPolynomialInProof_109 _ _

private theorem matrixDet_29 (hM : 2 ≤ M) (hd' : d' ≤ M) {k : ℕ} (hk : 2 ≤ k) (c : Bool)
    {h : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d')} (hh : ArithmeticAbelianHeightsCondition_436 M k h) :
    ArithmeticAbelianHeightsCondition_434 M (k + 3) (matrixDet_4 (polynomialMvPolynomial_9 c) d' h) := by
  refine ArithmeticAbelianHeightsCondition_434.det _ ?_ fun i j => ?_
  · rw [Fintype.card_fin]; exact hd'.trans (mBound_33 M _)
  · exact (ArithmeticAbelianHeightsCondition_436.divModByMonicUnique (monicPolynomial c) ((hdMono hM hd' c).mono (by omega))
      ((ArithmeticAbelianHeightsCondition_436.polynomialMvPolynomial_16 hM ((le_of_lt j.2).trans (hd'.trans (mBound_33 M k)))).mul hh)).coeff i

private theorem cardAddIdentity {τ : Type*} [Fintype τ] {N : ℕ} (hM : 2 ≤ M) (hN : N ≤ M)
    (hτ : Fintype.card τ ≤ 2 * M) {p : MvPolynomial τ ℤ} (hD : p.totalDegree ≤ N)
    (hB : ∀ m, |p.coeff m| ≤ (N : ℤ)) : ArithmeticAbelianHeightsCondition_434 M 3 p := by
  have h := TotalDegreeSupportCoeffCondition.cardInProof_81 hD hB
  have h1 : N + 1 ≤ arithmeticAbelianHeights_326 M 1 := by
    rw [addIdentity_911, mIdentity_53]; exact addBound_749 hN (by omega)
  have h2 : Fintype.card τ ≤ arithmeticAbelianHeights_326 M 1 := by
    rw [addIdentity_911, mIdentity_53, two_mul] at *
    exact hτ.trans (addBound_749 le_rfl le_rfl)
  have h3 : (N + 1) ^ Fintype.card τ ≤ arithmeticAbelianHeights_326 M 2 := by
    rw [addIdentity_911]; exact powBoundInProof_1139 h1 h2
  have h4 : N ≤ arithmeticAbelianHeights_326 M 2 := hN.trans (mBound_33 M 2)
  refine h.mono (hN.trans (mBound_33 M 3)) ?_
  rw [addIdentity_911]; exact mulBoundInProof_283 h3 h4

end Elements

section EvalMvPolynomialCondition

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem inlInr_130 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g : ℕ}
    (hg : g ≤ M) (hΦ : Fintype.card 𝒞.Φ ≤ M) {rangeEqTop : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)}
    (submoduleSpanInProof_54 : ∀ G ∈ rangeEqTop, ArithmeticAbelianHeightsCondition_434 M 4 G) (hW : ∀ f, ArithmeticAbelianHeightsCondition_434 M 4 (𝒞.W f)) (c : Bool)
    (i : arithmeticAbelianHeights_156 𝒞 d' rangeEqTop) :
    ArithmeticAbelianHeightsCondition_434 M 10 (inlInr_72 (d₀ := d₀) rangeEqTop g c i) := by
  rcases i with k | ⟨G, k⟩ | k
  · exact (monicPolynomialHdMono hM hd' (by norm_num) c
      ((monoPolynomial hM hd₀ c).comp ((polynomialHdGt hM hd' _).mono (by norm_num))) k).mono
      (by norm_num)
  · exact (monicPolynomialHdMono hM hd' (by norm_num) c
      (ArithmeticAbelianHeightsCondition_436.aeval (submoduleSpanInProof_54 G.1 G.2) (frameInProof_84 hM hd₀ hd' c)) k).mono (by norm_num)
  · refine monicPolynomialHdMono hM hd' (by norm_num) c (ArithmeticAbelianHeightsCondition_436.intermediateFieldGt ?_ ?_) k
    · refine ArithmeticAbelianHeightsCondition_436.mprInProof _ _ ?_ fun f _ => ?_
      · rw [Finset.card_univ]; exact hΦ.trans (mBound_33 M 7)
      · exact ((polynomialHdGt hM hd' _).mono (by norm_num)).mul
          ((ArithmeticAbelianHeightsCondition_436.aeval (hW f) (frameInProof_84 hM hd₀ hd' c)).pow (hg.trans (mBound_33 M 5)))
    · exact ((polynomialHdGt hM hd' _).pow (hg.trans (mBound_33 M 1))).mono (by norm_num)

private theorem hdHdMono (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M)
    (hwt : ∀ v, 𝒞.expBound v ≤ M) (i : depthInProof_11 𝒞 d') :
    ArithmeticAbelianHeightsCondition_434 M 8 (mvPolynomialInProof_236 (d₀ := d₀) i) := by
  rcases i with k | k | ⟨v, k⟩
  · exact (monicPolynomialHdMono hM hd' (by norm_num) true
      ((hdMono hM hd' false).comp ((polynomialHdGt hM hd' _).mono (by norm_num))) k).mono
      (by norm_num)
  · exact (monicPolynomialHdMono hM hd' (by norm_num) true
      (((polynomialHdGt hM hd' _).comp (polynomialHdGt hM hd' _)).intermediateFieldGt
        ((ArithmeticAbelianHeightsCondition_436.X hM).mono le_rfl)) k).mono (by norm_num)
  · refine monicPolynomialHdMono hM hd' (by norm_num) true (ArithmeticAbelianHeightsCondition_436.intermediateFieldGt ?_ ?_) k
    · exact ((frameInProof_84 hM hd₀ hd' false v).comp
        ((polynomialHdGt hM hd' _).mono (by norm_num))).mono (by norm_num)
    · exact ((cardUnivCardFinGt hM hd₀ hd' true _).pow
        ((hwt v).trans (mBound_33 M 4))).mul
        ((frameInProof_84 hM hd₀ hd' true v).mono (by norm_num))

private theorem matrixDetHd_2 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g a : ℕ}
    (hga : g * a ≤ arithmeticAbelianHeights_326 M 5) (c : Bool) :
    ArithmeticAbelianHeightsCondition_434 M 9 (mvPolynomialInProof_298 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g a c) :=
  matrixDet_29 hM hd' (by norm_num) c
    (((((monoPolynomial hM hd₀ c).derivPowerSeries).comp ((polynomialHdGt hM hd' _).mono (by norm_num))).mul
      ((polynomialHdGt hM hd' _).mono (by norm_num))).pow hga)

private theorem matrixDetHd (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) :
    ArithmeticAbelianHeightsCondition_434 M 7 (mvPolynomialInProof_258 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')) :=
  matrixDet_29 hM hd' (by norm_num) true (cardUnivCardFinGt hM hd₀ hd' true _)

private theorem maxMaxLe {k : ℕ} {E E' : mvPolynomialInProof_47 𝒞 d₀ d'} (hE : ArithmeticAbelianHeightsCondition_434 M k E)
    (hEImpl : ArithmeticAbelianHeightsCondition_434 M k E') : ArithmeticAbelianHeightsCondition_434 M (k + 3) (mvPolynomialInProof_337 E E') := by
  have hK : ∀ (T : depthInProof 𝒞 d₀ d' → Prop) [DecidablePred T] j, k ≤ j →
      max (supportSup_5 T E) (supportSup_5 T E') ≤ arithmeticAbelianHeights_326 M j := fun T _ j hj =>
    max_le ((totalDegreeBound_28 T E).trans (hE.1.trans (monotoneNatOfLeSuccAddIdentityLe M hj)))
      ((totalDegreeBound_28 T E').trans (hEImpl.1.trans (monotoneNatOfLeSuccAddIdentityLe M hj)))
  exact ((hE.mvPolynomialInProof_294 _ _ (hK _ k le_rfl)).mvPolynomialInProof_294 _ _ (hK _ (k + 1) (by omega))).mvPolynomialInProof_294 _ _
    (hK _ (k + 2) (by omega))

private theorem toNatUnfold_2 (𝒞 : Cone) (g e a : ℕ) :
    (depthInProof_4 (𝒞 := 𝒞) g e a).toNat ≤ a * e + 1 ∧
      (-(depthInProof_4 (𝒞 := 𝒞) g e a)).toNat ≤ a * g * 𝒞.k₁ := by
  unfold depthInProof_4
  have h1 : (0 : ℤ) ≤ a * g * 𝒞.k₁ := by positivity
  have h2 : (0 : ℤ) ≤ a * e := by positivity
  constructor <;> (rw [Int.toNat_le]; push_cast; nlinarith)

private theorem leTransAddIdentity (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g e a a' : ℕ}
    (hg : g ≤ M) (he : e ≤ M) (ha : a ≤ M) (ha' : a' ≤ M) (hk₁ : 𝒞.k₁ ≤ M) (i : Fin 3) :
    ArithmeticAbelianHeightsCondition_434 M 16 (mvPolynomialInProof_149 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) := by
  have hga : g * a ≤ arithmeticAbelianHeights_326 M 5 := by
    refine le_trans ?_ (monotoneNatOfLeSuccAddIdentityLe M (by norm_num : 1 ≤ 5))
    rw [addIdentity_911, mIdentity_53]; exact mulBoundInProof_283 hg ha
  have h2 : arithmeticAbelianHeights_326 M 1 ≤ arithmeticAbelianHeights_326 M 7 := monotoneNatOfLeSuccAddIdentityLe M (by norm_num)
  have hagImpl : a * g ≤ arithmeticAbelianHeights_326 M 1 := by
    rw [addIdentity_911, mIdentity_53]; exact mulBoundInProof_283 ha hg
  have hw := toNatUnfold_2 𝒞 g e a
  have hneg : (-(depthInProof_4 (𝒞 := 𝒞) g e a)).toNat ≤ arithmeticAbelianHeights_326 M 7 := by
    refine hw.2.trans (le_trans ?_ (monotoneNatOfLeSuccAddIdentityLe M (by norm_num : 2 ≤ 7)))
    rw [addIdentity_911]; exact mulBoundInProof_283 hagImpl (hk₁.trans (mBound_33 M 1))
  have hpos : (depthInProof_4 (𝒞 := 𝒞) g e a).toNat ≤ arithmeticAbelianHeights_326 M 7 := by
    refine hw.1.trans (le_trans ?_ (monotoneNatOfLeSuccAddIdentityLe M (by norm_num : 2 ≤ 7)))
    have : a * e ≤ arithmeticAbelianHeights_326 M 1 := by
      rw [addIdentity_911, mIdentity_53]; exact mulBoundInProof_283 ha he
    rw [addIdentity_911]; exact addBound_749 this ((by omega : 1 ≤ M).trans (mBound_33 M 1))
  have hnum : ArithmeticAbelianHeightsCondition_434 M 11 (mvPolynomialInProof_250 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') :=
    ((((ArithmeticAbelianHeightsCondition_434.X hM _).pow (by rw [mIdentity_53]; exact ha')).mono (by norm_num)).mul
      (matrixDetHd_2 hM hd₀ hd' hga true)).mul
      (((matrixDetHd hM hd₀ hd').pow hneg).mono (by norm_num))
  have hden : ArithmeticAbelianHeightsCondition_434 M 11 (mvPolynomialInProof_240 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') :=
    ((((ArithmeticAbelianHeightsCondition_434.X hM _).pow (by rw [mIdentity_53]; exact ha')).mono (by norm_num)).mul
      (matrixDetHd_2 hM hd₀ hd' hga false)).mul
      (((matrixDetHd hM hd₀ hd').pow hpos).mono (by norm_num))
  fin_cases i
  · exact (((ArithmeticAbelianHeightsCondition_434.X hM _).mono (k' := 14) (by norm_num)).mul (maxMaxLe hden hnum)).intermediateFieldGt
      (((ArithmeticAbelianHeightsCondition_434.X hM _).mono (k' := 14) (by norm_num)).mul (maxMaxLe hnum hden))
  · exact (((ArithmeticAbelianHeightsCondition_434.X hM _).mono (k' := 1) (by norm_num)).intermediateFieldGt
      ((ArithmeticAbelianHeightsCondition_434.X hM _).mul (ArithmeticAbelianHeightsCondition_434.X hM _))).mono (by norm_num)
  · exact ((((ArithmeticAbelianHeightsCondition_434.X hM _).mul (ArithmeticAbelianHeightsCondition_434.X hM _)).add ((ArithmeticAbelianHeightsCondition_434.X hM _).mul (ArithmeticAbelianHeightsCondition_434.X hM _))).intermediateFieldGt
      (ArithmeticAbelianHeightsCondition_434.ackMembership hM)).mono (by norm_num)

private theorem denInrInl (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hΔ : ArithmeticAbelianHeightsCondition_434 M 4 (𝒞.Δ α)) :
    ArithmeticAbelianHeightsCondition_434 M 17 (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) := by
  have hX : ArithmeticAbelianHeightsCondition_434 M 2 (X (den true) * X (den false) * X inrInl_3 : mvPolynomialInProof_47 𝒞 d₀ d') :=
    ((ArithmeticAbelianHeightsCondition_434.X hM _).mul (ArithmeticAbelianHeightsCondition_434.X hM _)).mul ((ArithmeticAbelianHeightsCondition_434.X hM _).mono (by norm_num))
  have hprodImpl : ArithmeticAbelianHeightsCondition_434 M 13 (∏ c : Bool,
      mvPolynomialInProof_59 (matrixDet_4 (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d'
        (Polynomial.derivative (polynomialMvPolynomial_9 c))) *
      mvPolynomialInProof_59 (matrixDet_4 (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d'
        ((Polynomial.derivative (polynomialMvPolynomial_18 c)).comp (polynomialMvPolynomial_15 c))) *
      mvPolynomialInProof_59 (matrixDet_4 (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d' (polynomialMvPolynomial_27 c))) := by
    refine ArithmeticAbelianHeightsCondition_434.inlMemInr _ _ ?_ fun c _ => ?_
    · rw [Finset.card_univ, Fintype.card_bool]; exact (by omega : 2 ≤ M).trans (mBound_33 M 12)
    · exact (((mvPolynomialInProof_945 (matrixDet_29 hM hd' (by norm_num) c
          (hdMono hM hd' c).derivPowerSeries)).mono (by norm_num)).mul
        (mvPolynomialInProof_945 (matrixDet_29 hM hd' (by norm_num) c
          ((monoPolynomial hM hd₀ c).derivPowerSeries.comp
            ((polynomialHdGt hM hd' _).mono (k' := 3) (by norm_num)))))).mul
        ((mvPolynomialInProof_945 (matrixDet_29 hM hd' (by norm_num) c
          ((polynomialHdGt hM hd' _).mono (k' := 2) (by norm_num)))).mono (by norm_num))
  exact ((((hX.mono (by norm_num)).mul hprodImpl).mul
    ((mvPolynomialInProof_945 (matrixDet_29 hM hd' (by norm_num) true
      (frameInProof_84 hM hd₀ hd' true (Sum.inl a₀)))).mono (by norm_num))).mul
    ((mvPolynomialInProof_945 (matrixDet_29 hM hd' (by norm_num) true
      (ArithmeticAbelianHeightsCondition_436.aeval hΔ (frameInProof_84 hM hd₀ hd' true)))).mono (by norm_num))).mul
    ((mvPolynomialInProof_945 (matrixDetHd hM hd₀ hd')).mono (by norm_num))

end EvalMvPolynomialCondition

section Final

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem addIdentityPowBoundLe (hM : 2 ≤ M) : 16 ≤ arithmeticAbelianHeights_326 M 1 := by
  rw [addIdentity_911, mIdentity_53]
  calc 16 ≤ (M + 2) ^ 2 := by nlinarith
    _ ≤ arithmeticAbelianHeights_37 M := powBoundInProof_1020   (by omega)

private theorem xBound_34 (hM : 2 ≤ M) {x : ℕ} (hx : x ≤ 16 * (M * M)) :
    x ≤ arithmeticAbelianHeights_326 M 2 := by
  refine hx.trans ?_
  rw [addIdentity_911]
  exact mulBoundInProof_283 (addIdentityPowBoundLe hM)
    (by rw [addIdentity_911, mIdentity_53]; exact mulBoundInProof_283 le_rfl le_rfl)

private theorem cardBound_290 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M)
    (hθ : Fintype.card 𝒞.θ ≤ M) (hη : Fintype.card 𝒞.η ≤ M) (hΦ : Fintype.card 𝒞.Φ ≤ M) :
    Fintype.card (depthInProof 𝒞 d₀ d') ≤ arithmeticAbelianHeights_326 M 2 := by
  refine xBound_34 hM ?_
  simp only [depthInProof, depthInProof_7, depthInProof_14, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_unit, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul hθ hd₀, Nat.mul_le_mul hη hd', Nat.mul_le_mul hΦ hd']

private theorem cardBound_230 (hM : 2 ≤ M) (hd' : d' ≤ M)
    (hθ : Fintype.card 𝒞.θ ≤ M) (hη : Fintype.card 𝒞.η ≤ M)
    {rangeEqTop : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)} (hgcImpl : rangeEqTop.card ≤ M) :
    Fintype.card (arithmeticAbelianHeights_97 𝒞 d' rangeEqTop) ≤ arithmeticAbelianHeights_326 M 2 := by
  refine xBound_34 hM ?_
  simp only [arithmeticAbelianHeights_97, arithmeticAbelianHeights_156, depthInProof_11, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
  nlinarith [Nat.mul_le_mul hgcImpl hd', Nat.mul_le_mul hθ hd', Nat.mul_le_mul hη hd']

def arithmeticAbelianHeights_133 (N a a' : ℕ) : ℕ := arithmeticAbelianHeights_326 (N + a + a' + 2) 20

private theorem computableGt_286 :
    Computable (fun x : ℕ × ℕ × ℕ => arithmeticAbelianHeights_133 x.1 x.2.1 x.2.2) :=
  ((primrecInProof_86 20).comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)) (Primrec.const 2))).to_comp

theorem hdHMdef : ConeMvPolynomialCondition_2 arithmeticAbelianHeights_133 := by
  intro 𝒞 N d₀ d' g e a a' a₀ α rangeEqTop hgcImpl submoduleSpanInProof_54 hθ hη hΦ hk₁ hwt hW hNatDegreeLeG_2 coeffInProof_63 hd₀ hd' hg he
  set M := N + a + a' + 2 with hMdefImpl
  have hM : 2 ≤ M := by omega
  have hN : N ≤ M := by omega
  have hτ : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * M := by rw [Fintype.card_sum]; omega
  have hHd : ∀ G ∈ rangeEqTop, ArithmeticAbelianHeightsCondition_434 M 4 G := fun G hG =>
    (cardAddIdentity hM hN hτ (submoduleSpanInProof_54 G hG).1 (submoduleSpanInProof_54 G hG).2).mono (by norm_num)
  have hW' : ∀ f, ArithmeticAbelianHeightsCondition_434 M 4 (𝒞.W f) := fun f =>
    (cardAddIdentity hM hN hτ (hW f).1 (hW f).2).mono (by norm_num)
  have hΔ : ArithmeticAbelianHeightsCondition_434 M 4 (𝒞.Δ α) := (cardAddIdentity hM hN hτ hNatDegreeLeG_2 coeffInProof_63).mono (by norm_num)
  have hwt' : ∀ v, 𝒞.expBound v ≤ M := by
    intro v; rcases v with _ | y
    · change 1 ≤ M; omega
    · exact (hwt y).trans hN
  have hU := (denInrInl (d₀ := d₀) (d' := d') hM (hd₀.trans hN) (hd'.trans hN) a₀ α hΔ).mono
    (k' := 20) (by norm_num)
  refine ⟨⟨(cardBound_290 hM (hd₀.trans hN) (hd'.trans hN) (hθ.trans hN) (hη.trans hN)
    (hΦ.trans hN)).trans (monotoneNatOfLeSuccAddIdentityLe M (by norm_num)),
    (cardBound_230 hM (hd'.trans hN) (hθ.trans hN) (hη.trans hN)
      (hgcImpl.trans hN)).trans (monotoneNatOfLeSuccAddIdentityLe M (by norm_num)), fun j => ?_⟩,
    hU.normLeEval.1, hU.normLeEval.2⟩
  rcases j with ⟨c, i⟩ | i | i
  · exact ((mvPolynomialInProof_945 (inlInr_130 hM (hd₀.trans hN) (hd'.trans hN) (hg.trans hN)
      (hΦ.trans hN) hHd hW' c i)).mono (by norm_num)).normLeEval
  · exact ((mvPolynomialInProof_945 (hdHdMono hM (hd₀.trans hN) (hd'.trans hN) hwt' i)).mono
      (by norm_num)).normLeEval
  · exact ((leTransAddIdentity hM (hd₀.trans hN) (hd'.trans hN) (hg.trans hN) (he.trans hN)
      (by omega) (by omega) (hk₁.trans hN) i).mono (by norm_num)).normLeEval

end Final

theorem computableCondition_41 : ComputableCondition_92 :=
  ⟨arithmeticAbelianHeights_133, computableGt_286, hdHMdef⟩

end Arithmetic.AbelianHeights
