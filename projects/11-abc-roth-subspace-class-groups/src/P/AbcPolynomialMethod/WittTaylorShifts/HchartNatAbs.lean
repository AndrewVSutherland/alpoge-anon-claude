import P.AbcPolynomialMethod.WittTaylorShifts.ArithmeticCondition2

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Fintype (card)

private theorem polynomialCondition_5 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P : MvPolynomial σ R}
    (h : PolynomialCondition w a P) (hab : a ≤ b) : PolynomialCondition w b P := fun d hd => (h d hd).trans hab

private theorem polynomialCondition_4 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P Q : MvPolynomial σ R}
    (hP : PolynomialCondition w a P) (hQ : PolynomialCondition w b Q) : PolynomialCondition w (a + b) (P * Q) := by
  classical
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul P Q hd)
  rw [map_add]
  exact Nat.add_le_add (hP x hx) (hQ y hy)

private theorem polynomialConditionMvPolynomial {σ R : Type} [CommSemiring R] (w : σ → ℕ) (v : σ) :
    PolynomialCondition w (w v) (X v : MvPolynomial σ R) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single v 1) (1 : R)).support := hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd')]
  simp [Finsupp.weight_apply]

private theorem polynomialConditionMvPolynomial_2 {σ R : Type} [CommSemiring R] (w : σ → ℕ) (r : R) :
    PolynomialCondition w 0 (C r : MvPolynomial σ R) := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd)]
  simp

private theorem polynomialCondition_2 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a : ℕ} {P : MvPolynomial σ R}
    (h : PolynomialCondition w a P) (k : ℕ) : PolynomialCondition w (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using polynomialConditionMvPolynomial_2 (R := R) w 1
  | succ k ih => exact polynomialCondition_5 (by rw [pow_succ]; exact polynomialCondition_4 ih h) (by rw [Nat.succ_mul])

private theorem polynomialConditionMemProd {σ R α : Type} [CommSemiring R] {w : σ → ℕ} {s : Finset α} {f : α → ℕ}
    {g : α → MvPolynomial σ R} (h : ∀ i ∈ s, PolynomialCondition w (f i) (g i)) :
    PolynomialCondition w (∑ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomialConditionMvPolynomial_2 (R := R) w 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact polynomialCondition_4 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private abbrev arithmeticInProof_147 (ι : Type) (m : ℕ) : Option ι ⊕ ι → ℕ := fun _ => m + 1

private def elimInr_39 {ι : Type} (m : ℕ) (o : Option ι) : elimInr (arithmeticInProof_147 ι m) :=
  ⟨(Sum.inl o, 0), Nat.succ_pos m⟩

private def elimInr_37 {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) : SharpInequalityReduction.jacInProof_2 n m → elimInr
    (arithmeticInProof_147 ι m)
  | Sum.inl v => ⟨(Sum.inl (v.1.map e.symm), (v.2 : ℕ)), v.2.isLt⟩
  | Sum.inr i => ⟨(Sum.inr (e.symm i), 0), Nat.succ_pos m⟩

private def elimInrDep_3 (p : ℕ) {κ : Type} {dep : κ → ℕ} (v : elimInr dep) : ℕ := p ^ v.1.2

private theorem elimInrIdentity_5 (p : ℕ) {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) (v :
    SharpInequalityReduction.jacInProof_2 n m) :
    elimInrDep_3 p (elimInr_37 e v) = SharpInequalityReduction.smoothTransitionLog p v := by
  rcases v with v | i
  · rfl
  · simp [elimInrDep_3, elimInr_37, SharpInequalityReduction.smoothTransitionLog]

private theorem finsuppIdentity_43 {p : ℕ} [Fact p.Prime] {ι : Type} {m : ℕ} (a : ProjectiveVarietiesCondition (arithmeticInProof_147 ι m)) :
    asIdealEqP p (1 : Option ι ⊕ ι → ℝ) a = (Finsupp.weight (elimInrDep_3 p) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, natDegreeBound, elimInrDep_3, arithmeticInProof_147, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul,
    smul_eq_mul, Pi.one_apply, one_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

private theorem depEqCoeff {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : Pt p κ A) (v : elimInr dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := by
  rw [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev, aeval_X]

private theorem powerSeriesEqAeval {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : Pt p κ A) (r : K) : ev K dep z (C r) = algebraMap K A r := by
  rw [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev, aeval_C]

private theorem mvPolynomialIdentity_32 {p : ℕ} {K : Type} [Field K] {κ A τ : Type} [CommRing A]
    [Algebra K A] {dep : κ → ℕ} (z : Pt p κ A) (g : τ → elimInr dep) (r : MvPolynomial τ K) :
    ev K dep z (rename g r) = aeval (fun i => (z (g i).1.1).coeff (g i).1.2) r := by
  rw [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev, aeval_rename]
  rfl

private theorem elimEqElimCoeff {p : ℕ} [Fact p.Prime] {A ι : Type} [CommRing A] {n m : ℕ}
    (e : ι ≃ Fin n) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (v :
        SharpInequalityReduction.jacInProof_2 n m) :
    ((Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (elimInr_37 e v).1.1).coeff (elimInr_37 e v).1.2 =
      SharpInequalityReduction.logValueImpl p u (fun i => u' (e.symm i)) (fun i => t (e.symm i)) v := by
  rcases v with ⟨o, j⟩ | i
  · cases o <;> rfl
  · simp [elimInr_37, SharpInequalityReduction.logValueImpl, WittVector.teichmuller_coeff_zero]

private theorem coeffIdentity_4 {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (x : WittVector p A)
    (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private def toNatInProof_5 (P : ℕ) (c : ℤ) (k : ℕ) : ℕ := c.toNat * (P + k) + (-c).toNat * (P - k)

private theorem toNatLeNatAbs {P k : ℕ} (c : ℤ) (hk : k ≤ P) : toNatInProof_5 P c k ≤ 2 * P * c.natAbs := by
  rw [toNatInProof_5, ← Int.toNat_add_toNat_neg_eq_natAbs]
  calc c.toNat * (P + k) + (-c).toNat * (P - k) ≤ c.toNat * (2 * P) + (-c).toNat * (2 * P) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    _ = 2 * P * (c.toNat + (-c).toNat) := by ring

private theorem natAbsEqToNat {A : Type} [CommRing A] (a x b : A) (c : ℤ) {P k : ℕ} (hk : k ≤ P)
    (h : x * a ^ (-c).toNat = a ^ c.toNat * b) :
    a ^ (P * c.natAbs) * x ^ k = a ^ toNatInProof_5 P c k * b ^ k := by
  rw [← Int.toNat_add_toNat_neg_eq_natAbs, toNatInProof_5]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  rcases le_total 0 c with hc | hc
  · have h0 : (-c).toNat = 0 := by omega
    rw [h0, pow_zero, mul_one] at h
    rw [h0, h]
    ring
  · have h0 : c.toNat = 0 := by omega
    rw [h0, pow_zero, one_mul] at h
    rw [h0, ← h]
    ring

private def depthInProof_10 (K : Type) [Field K] {ι : Type} {n : ℕ} (m P : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K) : idealMvPowerSeries K (arithmeticInProof_147 ι m) :=
  ∑ a ∈ r.support, C (r.coeff a) * ∏ i, X (elimInr_39 m none) ^ toNatInProof_5 P (c i) (a i) *
    X (elimInr_39 m (some (e.symm i))) ^ a i

private theorem elimEqCoeff {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n : ℕ} (m : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (r : MvPolynomial (Fin n) K)
    (hr : r ∈ submoduleMvPolynomial_2 p K n m) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A)
    (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (arithmeticInProof_147 ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (depthInProof_10 K m (p ^ m) e c r) = u.coeff 0 ^ (p ^ m * ∑ i, (c i).natAbs) * aeval x r := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  conv_rhs => rw [r.as_sum]
  rw [map_sum, Finset.mul_sum, depthInProof_10, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [map_mul, map_prod, map_pow, depEqCoeff, powerSeriesEqAeval, aeval_monomial]
  simp only [elimInr_39, Sum.elim_inl, Option.elim_none, Option.elim_some]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finset.mul_sum,
    ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (natAbsEqToNat _ _ _ _ (hsupp a ha i) (h i)).symm

private theorem polynomialConditionNatAbs {p : ℕ} {K : Type} [Field K] {ι : Type} {n : ℕ} (m : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K)
    (hr : r ∈ submoduleMvPolynomial_2 p K n m) :
    PolynomialCondition (elimInrDep_3 p) (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m)
      (depthInProof_10 K m (p ^ m) e c r) := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  have hsum : ∑ i : Fin n, (2 * p ^ m * (c i).natAbs + p ^ m) =
      2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  refine PolynomialCondition.mprInProof fun a ha => ?_
  refine polynomialCondition_5 (polynomialCondition_4 (polynomialConditionMvPolynomial_2 _ _) (polynomialConditionMemProd (f := fun i => 2 * p ^ m * (c i).natAbs + p ^ m)
    fun i _ => ?_)) (by rw [zero_add, hsum])
  refine polynomialCondition_5 (polynomialCondition_4 (polynomialCondition_2 (polynomialConditionMvPolynomial _ _) _) (polynomialCondition_2 (polynomialConditionMvPolynomial _ _) _)) ?_
  simp only [elimInrDep_3, elimInr_39, pow_zero, mul_one]
  exact Nat.add_le_add (toNatLeNatAbs _ (hsupp a ha i)) (hsupp a ha i)

private def elimInrSubalgebraEnd (K : Type) [Field K] {ι : Type} {n : ℕ} (m P N₀ : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (subalgebraEnd_3 : MvPolynomial (SharpInequalityReduction.jacInProof_2 n m) (MvPolynomial (Fin n) K)) :
    idealMvPowerSeries K (arithmeticInProof_147 ι m) :=
  X (elimInr_39 m none) ^ N₀ * ∑ b ∈ subalgebraEnd_3.support, depthInProof_10 K m P e c (subalgebraEnd_3.coeff b) *
    ∏ v ∈ b.support, X (elimInr_37 e v) ^ b v

private theorem elimEqCoeff_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n m : ℕ} (N₀ : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (subalgebraEnd_3 : MvPolynomial (SharpInequalityReduction.jacInProof_2 n m) (MvPolynomial (Fin n) K))
    (hSubalgebraEndMembership : ∀ b, subalgebraEnd_3.coeff b ∈ submoduleMvPolynomial_2 p K n m)
    (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (arithmeticInProof_147 ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (elimInrSubalgebraEnd K m (p ^ m) N₀ e c subalgebraEnd_3) = u.coeff 0 ^ (N₀ + p ^ m * ∑ i, (c i).natAbs) *
        eval₂ (aeval x).toRingHom
          (SharpInequalityReduction.logValueImpl p u (fun i => u' (e.symm i)) fun i => t (e.symm i)) subalgebraEnd_3 := by
  rw [elimInrSubalgebraEnd, map_mul, map_pow, depEqCoeff, map_sum, eval₂_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, elimEqCoeff m e c _ (hSubalgebraEndMembership b) u u' t x h, map_prod]
  simp only [map_pow, depEqCoeff, elimEqElimCoeff, elimInr_39, Sum.elim_inl, Option.elim_none,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  ring

private theorem polynomialConditionNatAbs_2 {p : ℕ} {K : Type} [Field K] {ι : Type} {n m : ℕ} (N₀ κ : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (subalgebraEnd_3 : MvPolynomial (SharpInequalityReduction.jacInProof_2 n m) (MvPolynomial
        (Fin n) K))
    (hSubalgebraEndMembership : ∀ b, subalgebraEnd_3.coeff b ∈ submoduleMvPolynomial_2 p K n m) (hW : PolynomialCondition (SharpInequalityReduction.smoothTransitionLog p) κ subalgebraEnd_3) :
    PolynomialCondition (elimInrDep_3 p) (N₀ + (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m + κ))
      (elimInrSubalgebraEnd K m (p ^ m) N₀ e c subalgebraEnd_3) := by
  refine polynomialCondition_4 (polynomialCondition_5 (polynomialCondition_2 (polynomialConditionMvPolynomial _ _) N₀) (by simp [elimInrDep_3, elimInr_39])) ?_
  refine PolynomialCondition.mprInProof fun b hb => polynomialCondition_4 (polynomialConditionNatAbs m e c _ (hSubalgebraEndMembership b)) ?_
  refine polynomialCondition_5 (polynomialConditionMemProd fun v _ => polynomialCondition_2 (polynomialConditionMvPolynomial _ _) (b v)) ?_
  refine le_of_eq_of_le ?_ (hW b hb)
  simp only [elimInrIdentity_5, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]

private theorem supportEqFinsupp_3 {p : ℕ} {A : Type} [CommRing A] {n m : ℕ} (y : Fin n → A)
    (b : Fin n × Fin m →₀ ℕ) :
    ∏ v ∈ b.support, (y v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v = ∏ i, y i ^ Finsupp.weight
        (SharpInequalityReduction.natCastNonneg p i) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1
      (fun i _ hi => by simp [SharpInequalityReduction.natCastNonneg, Ne.symm hi]) (by simp)]
  simp only [SharpInequalityReduction.natCastNonneg, ↓reduceIte]
  rw [← pow_mul, mul_comm]

private theorem supportRenameEqCoeff {p : ℕ} {K : Type} [Field K] {ι A : Type} [Fintype ι]
    [CommRing A] [Algebra K A] {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : SharpInequalityReduction.mvPolynomialInProof_51 (MvPolynomial (Fin n) K) n m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b ≤ D * p ^ m) (x : Pt p
        ι A)
    (x' : Fin n → A) (hx : ∀ i, (x (e.symm i)).coeff 0 * x' i = 1) :
    ev K (fun _ : ι => m + 1) x (supportRename p K e m D q) = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      eval₂ (aeval fun i => (x (e.symm i)).coeff 0).toRingHom
        (fun v => (x (e.symm v.1)).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q := by
  rw [supportRename, map_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have key : (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ∏ v ∈ b.support, (x' v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v =
      ∏ i, (x (e.symm i)).coeff 0 ^ (D * p ^ m - Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b) := by
    rw [supportEqFinsupp_3, ← e.symm.prod_comp (fun l => (x l).coeff 0), ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hD b hb i)
    rw [hd, Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow, hx, one_pow, one_mul]
  simp only [map_mul, map_prod, map_pow, depEqCoeff, mvPolynomialIdentity_32]
  simp only [elimInr_2, elimInr_6, mul_pow, Finset.prod_mul_distrib, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [← key]
  ring

private theorem supportRename_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}
    [Fintype ι] (e : ι ≃ Fin (card ι)) (m D k : ℕ)
    (q : SharpInequalityReduction.mvPolynomialInProof_51 (MvPolynomial (Fin (card ι)) K) (card ι) m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b ≤ D * p ^ m) (c : ι →
        ℤ) (ε N κ N' N₀ : ℕ)
    (hC : SharpInequalityReduction.SubalgebraEndMvPolynomialCondition p K (submoduleMvPolynomial_2 p K (card ι) m) κ q (fun i => c (e.symm i)) ε N')
    (hN : N * p ^ m = N₀ + p ^ m * ∑ l, (c l).natAbs + N')
    (hk : κ + N₀ + 2 * (p ^ m * ∑ l, (c l).natAbs) + card ι * p ^ m ≤ k * p ^ m) :
    SubmoduleDepWittVectorCondition p m K (supportRename p K e m D q) D k c ε N := by
  obtain ⟨subalgebraEnd_3, hSubalgebraEnd_3, hSubalgebraEnd_2, hSubalgebraEndMembership⟩ := hC
  have hsum : ∑ i, (c (e.symm i)).natAbs = ∑ l, (c l).natAbs :=
    e.symm.sum_comp fun l => (c l).natAbs
  refine ⟨elimInrSubalgebraEnd K m (p ^ m) N₀ e (fun i => c (e.symm i)) subalgebraEnd_3, ?_, ?_⟩
  · have hW := polynomialConditionNatAbs_2 N₀ κ e (fun i => c (e.symm i)) subalgebraEnd_3 hSubalgebraEnd_3 hSubalgebraEnd_2
    rw [hsum] at hW
    intro a ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := by
      have := (Fact.out : p.Prime).pos
      positivity
    change asIdealEqP p 1 a ≤ _
    rw [finsuppIdentity_43, div_le_iff₀ hp]
    exact_mod_cast (hW a (Finset.mem_coe.mp ha)).trans (by omega)
  · intro A _ _ x u' u t hx hu ht hxu
    have hx' : ∀ i, (x (e.symm i)).coeff 0 * ↑(hx (e.symm i)).unit⁻¹ = 1 :=
      fun i => (hx (e.symm i)).mul_val_inv
    have hlev : ∀ l, (x l).coeff 0 * u.coeff 0 ^ (-c l).toNat =
        u.coeff 0 ^ (c l).toNat * (u' l).coeff 0 := by
      intro l
      have h0 := hxu l 0 (Nat.succ_pos m)
      rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeffIdentity_4,
        coeffIdentity_4] at h0
    have hform := hSubalgebraEndMembership A (aeval fun i => (x (e.symm i)).coeff 0) (fun i => x (e.symm i))
      (fun i => u' (e.symm i)) u (fun i => ↑(hx (e.symm i)).unit⁻¹) (fun i => t (e.symm i)) hx' hu
      (fun i => ht (e.symm i)) (fun i j hj => hxu (e.symm i) j (Nat.lt_succ_of_le hj))
    rw [supportRenameEqCoeff e m D q hD x _ hx',
      elimEqCoeff_2 N₀ e (fun i => c (e.symm i)) subalgebraEnd_3 hSubalgebraEnd_3 u u' t _ (fun i => hlev (e.symm i)),
      ← hform, hsum, hN]
    ring

theorem hchartNatAbs : PrimeCharPCondition_70 := by
  intro p _ K _ _ hC ι _ _ e l _g m D W q _ hOneLeLogDiscr hnW hV coeffCondition_101 hqW hchart e' ε N hK
  obtain ⟨hZImpl, hF, hCr⟩ := hC
  have hsum : ∑ i, (e' (e.symm i)).natAbs = ∑ l, (e' l).natAbs :=
    e.symm.sum_comp fun l => (e' l).natAbs
  have hnPImpl : card ι * p ^ m ≤ W * p ^ m := Nat.mul_le_mul_right _ hnW
  rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨⟨l₀, hl₀⟩, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine supportRename_2 e m D _ q coeffCondition_101 0 0 0 (2 * (W * p ^ m)) 0 0
      (hZImpl _ _ _ _ _ q hV hqW) (by simp) ?_
    simp only [Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero, mul_zero, add_zero]
    have e1 : (5 * W + D) * p ^ m = 5 * (W * p ^ m) + D * p ^ m := by ring
    omega
  · have hcF : ¬ (p : ℤ) ∣ e' (e.symm (e l₀)) := by simpa using hl₀
    have hSubIdentity_3 := hF _ _ _ _ _ q hV hqW (fun i => e' (e.symm i)) (e l₀) _ hcF (hchart _ _)
    rw [hsum] at hSubIdentity_3
    generalize hM : min ((l + 10 * card ι + 10 + ∑ l, (e' l).natAbs) * p ^ m) (W * p ^ m) = M at hSubIdentity_3
    have h1 : M ≤ (D + ∑ l, (e' l).natAbs) * p ^ m := by
      rw [← hM]
      exact (min_le_left _ _).trans (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨N₀, hN₀⟩ := Nat.exists_eq_add_of_le (show M + p ^ m * ∑ l, (e' l).natAbs ≤
        (D + 2 * ∑ l, (e' l).natAbs) * p ^ m by
      generalize ∑ l, (e' l).natAbs = S at h1 ⊢
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega)
    refine supportRename_2 e m D _ q coeffCondition_101 e' 0            _ _ _ N₀ hSubIdentity_3 ?_ ?_
    · rw [hN₀]
      ring
    · generalize ∑ l, (e' l).natAbs = S at h1 hN₀ ⊢
      have e1 : (5 * W + D + 3 * S) * p ^ m =
          5 * (W * p ^ m) + (D + S) * p ^ m + 2 * (p ^ m * S) := by
        ring
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega
  · refine supportRename_2 e m D _ q coeffCondition_101 e' 1 _ _ _ 0 (hCr _ _ _ _ _ q hV hqW _) (by ring) ?_
    generalize ∑ l, (e' l).natAbs = S
    have e1 : (5 * W + D + 3 * S) * p ^ m = 5 * (W * p ^ m) + D * p ^ m + 3 * (p ^ m * S) := by ring
    omega

end ExplicitBounds.NumberFieldAbc.GrowthSteps
