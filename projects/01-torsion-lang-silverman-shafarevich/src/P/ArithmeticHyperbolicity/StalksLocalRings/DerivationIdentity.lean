import P.ArithmeticHyperbolicity.StalksLocalRings.DerivationCarrier2

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section LocalRing

variable {Y : Model k K} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.chartImpl b)}

private theorem mulNotMemAsIdeal_3 {s t : Y.chartImpl b} (hs : s ∉ q.asIdeal) (ht : t ∉ q.asIdeal) :
    s * t ∉ q.asIdeal := fun h => (q.isPrime.mem_or_mem h).elim hs ht

private theorem mulMemLocalRing_2 {y w : K} (hy : y ∈ Y.localRingImpl b q) (hw : w ∈ Y.localRingImpl b q) :
    y * w ∈ Y.localRingImpl b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨t, ht, htwImpl⟩ := hw
  refine ⟨s * t, mulNotMemAsIdeal_3 hs ht, ?_⟩
  have e : ((s * t : Y.chartImpl b) : K) * (y * w) = ((s : K) * y) * ((t : K) * w) := by
    rw [MulMemClass.coe_mul]; ring
  rw [e]
  exact mul_mem hsy htwImpl

private theorem addMemLocalRing {y w : K} (hy : y ∈ Y.localRingImpl b q) (hw : w ∈ Y.localRingImpl b q) :
    y + w ∈ Y.localRingImpl b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨t, ht, htwImpl⟩ := hw
  refine ⟨s * t, mulNotMemAsIdeal_3 hs ht, ?_⟩
  have e : ((s * t : Y.chartImpl b) : K) * (y + w) =
      (t : K) * ((s : K) * y) + (s : K) * ((t : K) * w) := by
    rw [MulMemClass.coe_mul]; ring
  rw [e]
  exact add_mem (mul_mem t.2 hsy) (mul_mem s.2 htwImpl)

private theorem localRingMembership_8 {y : K} (hy : y ∈ Y.localRingImpl b q) : -y ∈ Y.localRingImpl b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  exact ⟨s, hs, by rw [mul_neg]; exact neg_mem hsy⟩

variable (Y b q) in
private def subringInProof_178 : Subring K where
  carrier := Y.localRingImpl b q
  mul_mem' := mulMemLocalRing_2
  one_mem' := wMemLocalRing Y b q (one_mem _)
  add_mem' := addMemLocalRing
  zero_mem' := wMemLocalRing Y b q (zero_mem _)
  neg_mem' := localRingMembership_8

private theorem subringIffLocalRing {y : K} : y ∈ subringInProof_178 Y b q ↔ y ∈ Y.localRingImpl b q := Iff.rfl

private theorem subMemLocalRing {y w : K} (hy : y ∈ Y.localRingImpl b q) (hw : w ∈ Y.localRingImpl b q) :
    y - w ∈ Y.localRingImpl b q := by
  rw [sub_eq_add_neg]; exact addMemLocalRing hy (localRingMembership_8 hw)

private theorem tNotMemAsIdeal_2 {ι : Type} [Finite ι] (y : ι → K)
    (hy : ∀ i, y i ∈ Y.localRingImpl b q) :
    ∃ t : Y.chartImpl b, t ∉ q.asIdeal ∧ ∀ i, (t : K) * y i ∈ Y.chartImpl b := by
  classical
  have := Fintype.ofFinite ι
  choose s hs hsy using hy
  refine ⟨∏ i, s i, fun h => ?_, fun i => ?_⟩
  · exact (q.asIdeal.primeCompl.prod_mem fun i _ => hs i) h
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have e : (((∏ j ∈ Finset.univ.erase i, s j) * s i : Y.chartImpl b) : K) * y i =
        ((∏ j ∈ Finset.univ.erase i, s j : Y.chartImpl b) : K) * ((s i : K) * y i) := by
      rw [MulMemClass.coe_mul]; ring
    rw [e]
    exact mul_mem (Subtype.prop _) (hsy i)

private theorem localRingMembership_12 (E : Derivation k K K) (hE : ∀ y ∈ Y.chartImpl b, E y ∈ Y.chartImpl b)
    {y : K} (hy : y ∈ Y.localRingImpl b q) : E y ∈ Y.localRingImpl b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  refine ⟨s * s, mulNotMemAsIdeal_3 hs hs, ?_⟩
  have e : ((s * s : Y.chartImpl b) : K) * E y =
      (s : K) * E ((s : K) * y) - E (s : K) * ((s : K) * y) := by
    rw [E.leibniz, smul_eq_mul, smul_eq_mul, MulMemClass.coe_mul]; ring
  rw [e]
  exact sub_mem (mul_mem s.2 (hE _ hsy)) (mul_mem (hE _ s.2) hsy)

private theorem chartMembership_17 (E : Derivation k K K)
    (hE : ∀ i, E (Y.x i / Y.x b) ∈ Y.chartImpl b) : ∀ y ∈ Y.chartImpl b, E y ∈ Y.chartImpl b := by
  intro y hy
  have hy' : y ∈ Algebra.adjoin k (Set.range fun i => Y.x i / Y.x b) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hE i
  | algebraMap r => rw [E.map_algebraMap]; exact zero_mem _
  | add x w _ _ hx hw => rw [map_add]; exact add_mem hx hw
  | mul x w hx' hw' hx hw =>
    have hx'' : x ∈ Y.chartImpl b := hx'
    have hw'' : w ∈ Y.chartImpl b := hw'
    rw [E.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx'' hw) (mul_mem hw'' hx)

private theorem submoduleChartIffChart_5 {J : Submodule (Y.chartImpl b) K} {w : DerivationCarrier k K} :
    w ∈ submoduleChart Y b J ↔ (∀ y ∈ Y.chartImpl b, w.1 y ∈ Y.chartImpl b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.chartImpl b := Iff.rfl

end LocalRing

private theorem prodEqSum_30 {ι : Type} (E : Derivation k K K) {z : ι → K} (hz : ∀ i, z i ≠ 0)
    (a : ι → ℕ) (S : Finset ι) :
    E (∏ i ∈ S, z i ^ a i) = (∑ i ∈ S, (a i : K) * (E (z i) / z i)) * ∏ i ∈ S, z i ^ a i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, E.leibniz, ih, E.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    have hzjImpl := hz j
    rcases Nat.eq_zero_or_pos (a j) with h | h
    · simp only [h, Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, mul_zero, add_zero]
    · obtain ⟨r, hr⟩ : ∃ r, a j = r + 1 := ⟨a j - 1, by omega⟩
      simp only [hr, Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring

variable [CharZero k] {n s d : ℕ} {Y₀ Y : Model k K} {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}
  {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.chartImpl b)} {z : Fin n → K}
  {a : Fin n → ℕ} {l : Fin s}

omit [CharZero k] in
private theorem prodIdentity_114 (hz : ∀ i, z i ≠ 0) (D : Derivation k K K) (m : Fin n)
    (hD : ∀ i, D (z i) = if i = m then 1 else 0) :
    smoothTransitionLog z a m * D (∏ i, z i ^ a i) = (a m : K) * ∏ i, z i ^ a i := by
  rw [prodEqSum_30 D hz a, ← mul_assoc]
  congr 1
  simp only [hD, ite_div, one_div, zero_div, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  unfold smoothTransitionLog
  split_ifs with h
  · field_simp [hz m]
  · have h0 : a m = 0 := by omega
    simp [h0]

omit [CharZero k] in
private theorem localRingMembership_11 (hloc : LocalRingUnivCondition Y₀ Y g d b₀ b q z a l) (m : Fin n) :
    smoothTransitionLog z a m ∈ Y.localRingImpl b q := by
  unfold smoothTransitionLog
  split_ifs
  · exact (hloc.1 m).1
  · exact wMemLocalRing Y b q (one_mem _)

omit [CharZero k] in
private theorem aevalNeZero_50 (hloc : LocalRingUnivCondition Y₀ Y g d b₀ b q z a l) :
    aevalInProof_9 Y₀ g d b₀ l ≠ 0 :=
  div_ne_zero hloc.2.2.1 (pow_ne_zero _ (Y₀.x_ne b₀))

omit [CharZero k] in
private theorem prodNeZero_10 (hloc : LocalRingUnivCondition Y₀ Y g d b₀ b q z a l) :
    ∏ i, z i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hloc.1 i).2.1

omit [CharZero k] in
private theorem aevalMemLocalRing (hloc : LocalRingUnivCondition Y₀ Y g d b₀ b q z a l)
    (D : Derivation k K K) (m : Fin n) (hD : ∀ i, D (z i) = if i = m then 1 else 0)
    (hMem_2 : ∀ w ∈ Y.localRingImpl b q, D w ∈ Y.localRingImpl b q) (l' : Fin s) :
    smoothTransitionLog z a m * D (aevalInProof_9 Y₀ g d b₀ l') / aevalInProof_9 Y₀ g d b₀ l ∈ Y.localRingImpl b q := by
  have rEqZero := aevalNeZero_50 hloc
  have hπ := prodNeZero_10 hloc
  have integerInProof_25 := prodIdentity_114 (a := a) (fun i => (hloc.1 i).2.1) D m hD
  obtain ⟨u, hu, hfu⟩ : ∃ u ∈ Y.localRingImpl b q, aevalInProof_9 Y₀ g d b₀ l' = u * ∏ i, z i ^ a i :=
    ⟨_, hloc.2.2.2.2 l', (div_mul_cancel₀ _ hπ).symm⟩
  obtain ⟨w, hw, hDvdNegIdentity⟩ : ∃ w ∈ Y.localRingImpl b q, ∏ i, z i ^ a i = w * aevalInProof_9 Y₀ g d b₀ l :=
    ⟨_, hloc.2.2.2.1, (div_mul_cancel₀ _ rEqZero).symm⟩
  have e : smoothTransitionLog z a m * D (aevalInProof_9 Y₀ g d b₀ l') / aevalInProof_9 Y₀ g d b₀ l =
      ((a m : K) * u + smoothTransitionLog z a m * D u) * w := by
    rw [hfu, D.leibniz, smul_eq_mul, smul_eq_mul]
    have e2 : smoothTransitionLog z a m * (u * D (∏ i, z i ^ a i) + (∏ i, z i ^ a i) * D u) =
        u * (smoothTransitionLog z a m * D (∏ i, z i ^ a i)) +
          (∏ i, z i ^ a i) * (smoothTransitionLog z a m * D u) := by
      ring
    rw [e2, integerInProof_25, hDvdNegIdentity]
    field_simp
  rw [e]
  refine mulMemLocalRing_2 (addMemLocalRing (mulMemLocalRing_2 ?_ hu) (mulMemLocalRing_2 (localRingMembership_11 hloc m)
    (hMem_2 u hu))) hw
  exact wMemLocalRing Y b q (natCast_mem _ _)

omit [CharZero k] in
private theorem prodMemLocalRing_2 (hloc : LocalRingUnivCondition Y₀ Y g d b₀ b q z a l) {h : K}
    (hh : h ∈ submoduleChart_2 Y₀ Y g d b₀ b) : h / ∏ i, z i ^ a i ∈ Y.localRingImpl b q := by
  have hh' : h ∈ Submodule.span (Y.chartImpl b) (Set.range (aevalInProof_9 Y₀ g d b₀)) := hh
  clear hh
  induction hh' using Submodule.span_induction with
  | mem x hx => obtain ⟨l', rfl⟩ := hx; exact hloc.2.2.2.2 l'
  | zero => rw [zero_div]; exact wMemLocalRing Y b q (zero_mem _)
  | add x w _ _ hx hw => rw [add_div]; exact addMemLocalRing hx hw
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact mulMemLocalRing_2 (wMemLocalRing Y b q r.2) hx

omit [CharZero k] in
private theorem submoduleChartMembership (E : Derivation k K K) (hE : ∀ y ∈ Y.chartImpl b, E y ∈ Y.chartImpl b)
    (hgen : ∀ l', E (aevalInProof_9 Y₀ g d b₀ l') ∈ submoduleChart_2 Y₀ Y g d b₀ b) :
    ∀ h ∈ submoduleChart_2 Y₀ Y g d b₀ b, E h ∈ submoduleChart_2 Y₀ Y g d b₀ b := by
  intro h hh
  have hh' : h ∈ Submodule.span (Y.chartImpl b) (Set.range (aevalInProof_9 Y₀ g d b₀)) := hh
  clear hh
  induction hh' using Submodule.span_induction with
  | mem x hx => obtain ⟨l', rfl⟩ := hx; exact hgen l'
  | zero => rw [map_zero]; exact zero_mem _
  | add x w _ _ hx hw => rw [map_add]; exact add_mem hx hw
  | smul r x hx' hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, E.leibniz, smul_eq_mul, smul_eq_mul, mul_comm x]
    have hx'' : x ∈ submoduleChart_2 Y₀ Y g d b₀ b := hx'
    exact add_mem ((submoduleChart_2 Y₀ Y g d b₀ b).smul_mem r hx)
      ((submoduleChart_2 Y₀ Y g d b₀ b).smul_mem ⟨E r, hE r r.2⟩ hx'')

private theorem localRingMembership_6 (hloc : LocalRingUnivCondition Y₀ Y g d b₀ b q z a l) (E : Derivation k K K)
    (hEcImpl : ∀ y ∈ Y.chartImpl b, E y ∈ Y.chartImpl b)
    (hELeJ : ∀ h ∈ submoduleChart_2 Y₀ Y g d b₀ b, E h ∈ submoduleChart_2 Y₀ Y g d b₀ b) (m : Fin n)
    (ham : 0 < a m) : E (z m) / z m ∈ Y.localRingImpl b q := by
  classical
  have hz : ∀ i, z i ≠ 0 := fun i => (hloc.1 i).2.1
  have hzO : ∀ i, z i ∈ Y.localRingImpl b q := fun i => (hloc.1 i).1
  have hAlgebraMapMemO_2 : ∀ y ∈ Y.localRingImpl b q, E y ∈ Y.localRingImpl b q := fun y hy => localRingMembership_12 E hEcImpl hy
  have rEqZero := aevalNeZero_50 hloc
  have hπ := prodNeZero_10 hloc
  obtain ⟨w, hw, hDvdNegIdentity⟩ : ∃ w ∈ Y.localRingImpl b q, ∏ i, z i ^ a i = w * aevalInProof_9 Y₀ g d b₀ l :=
    ⟨_, hloc.2.2.2.1, (div_mul_cancel₀ _ rEqZero).symm⟩
  have hfl : aevalInProof_9 Y₀ g d b₀ l ∈ submoduleChart_2 Y₀ Y g d b₀ b := Submodule.subset_span ⟨l, rfl⟩
  have h1 : E (∏ i, z i ^ a i) / ∏ i, z i ^ a i ∈ Y.localRingImpl b q := by
    have e : E (∏ i, z i ^ a i) = E w * aevalInProof_9 Y₀ g d b₀ l + w * E (aevalInProof_9 Y₀ g d b₀ l) := by
      rw [hDvdNegIdentity, E.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have e2 : E (∏ i, z i ^ a i) / ∏ i, z i ^ a i = E w * (aevalInProof_9 Y₀ g d b₀ l / ∏ i, z i ^ a i) +
        w * (E (aevalInProof_9 Y₀ g d b₀ l) / ∏ i, z i ^ a i) := by
      rw [e]; ring
    rw [e2]
    exact addMemLocalRing (mulMemLocalRing_2 (hAlgebraMapMemO_2 w hw) (hloc.2.2.2.2 l))
      (mulMemLocalRing_2 hw (prodMemLocalRing_2 hloc (hELeJ _ hfl)))
  rw [prodEqSum_30 E hz a Finset.univ, mul_div_assoc, div_self hπ, mul_one] at h1
  have hMulIdentity_11 : ∏ j ∈ Finset.univ.erase m, z j ∈ Y.localRingImpl b q :=
    subringIffLocalRing.mp (prod_mem fun j _ => subringIffLocalRing.mpr (hzO j))
  have h2 := mulMemLocalRing_2 h1 hMulIdentity_11
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), add_mul, Finset.sum_mul] at h2
  have h3 : ∑ i ∈ Finset.univ.erase m, (a i : K) * (E (z i) / z i) *
      ∏ j ∈ Finset.univ.erase m, z j ∈ Y.localRingImpl b q := by
    refine subringIffLocalRing.mp (sum_mem fun i hi => subringIffLocalRing.mpr ?_)
    have e : (a i : K) * (E (z i) / z i) * ∏ j ∈ Finset.univ.erase m, z j =
        (a i : K) * E (z i) * ∏ j ∈ (Finset.univ.erase m).erase i, z j := by
      rw [← Finset.mul_prod_erase _ _ hi]
      field_simp [hz i]
    rw [e]
    refine mulMemLocalRing_2 (mulMemLocalRing_2 (wMemLocalRing Y b q (natCast_mem _ _))
      (hAlgebraMapMemO_2 _ (hzO i))) ?_
    exact subringIffLocalRing.mp (prod_mem fun j _ => subringIffLocalRing.mpr (hzO j))
  have h4 : (a m : K) * E (z m) * (∏ j ∈ Finset.univ.erase m, z j) / z m ∈ Y.localRingImpl b q := by
    have := subMemLocalRing h2 h3
    convert this using 1
    field_simp [hz m]
    ring
  have h5 := (hloc.1 m).2.2 _ (mulMemLocalRing_2 (wMemLocalRing Y b q (natCast_mem _ _))
    (hAlgebraMapMemO_2 _ (hzO m))) h4
  have ha0 : (a m : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K)]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr ham.ne')
  have hinv : ((a m : K))⁻¹ ∈ Y.localRingImpl b q := by
    refine wMemLocalRing Y b q ?_
    rw [← map_natCast (algebraMap k K), ← map_inv₀]
    exact Subalgebra.algebraMap_mem _ _
  have := mulMemLocalRing_2 hinv h5
  convert this using 1
  field_simp

theorem derivationIdentity_29 (hK : HasTrdeg k K n) (hloc : LocalRingUnivCondition Y₀ Y g d b₀ b q z a l) :
    ∃ (D : Fin n → Derivation k K K) (v : Module.Basis (Fin (n + 1)) K (DerivationCarrier k K)),
      (∀ m i, D m (z i) = if i = m then 1 else 0) ∧
      (∀ m, ∀ w ∈ Y.localRingImpl b q, D m w ∈ Y.localRingImpl b q) ∧
      ⇑v = derivationCarrier (smoothTransitionLog z a) D (Y.x b) ∧
      (∀ (E : Derivation k K K) (c : K), v.repr (E, c) 0 = c + E (Y.x b) / Y.x b ∧
        ∀ m : Fin n, v.repr (E, c) m.succ = E (z m) / smoothTransitionLog z a m) ∧
      (∀ m, ∃ t : Y.chartImpl b, t ∉ q.asIdeal ∧
        (t : K) • v m ∈ submoduleChart Y b (submoduleChart_2 Y₀ Y g d b₀ b)) ∧
      ∀ w ∈ submoduleChart Y b (submoduleChart_2 Y₀ Y g d b₀ b), ∀ m, v.repr w m ∈ Y.localRingImpl b q := by
  classical
  obtain ⟨D, hD, hMem_2, hsum⟩ := derivationEqSum_7 hK hloc
  have hζ : ∀ m, smoothTransitionLog z a m ≠ 0 := fun m => by
    unfold smoothTransitionLog
    split_ifs
    exacts [(hloc.1 m).2.1, one_ne_zero]
  obtain ⟨v, hvImpl, hrepr⟩ := derivationCarrierIdentity_2 hζ hD hsum
  refine ⟨D, v, hD, hMem_2, hvImpl, hrepr, fun m => ?_, fun w hw m => ?_⟩
  · refine Fin.cases ?_ (fun m => ?_) m
    · refine ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
      rw [hvImpl, derivationCarrier, Fin.cons_zero, OneMemClass.coe_one, one_smul]
      refine submoduleChartIffChart_5.mpr ⟨fun _ _ => zero_mem _, fun _ _ => zero_mem _, ?_⟩
      simp only [Derivation.zero_apply, zero_div, add_zero]
      exact one_mem _
    · obtain ⟨t₁, ht₁, h₁⟩ := tNotMemAsIdeal_2 (q := q)
        (fun i : Fin (Y.M + 1) => smoothTransitionLog z a m * D m (Y.x i / Y.x b))
        (fun i => mulMemLocalRing_2 (localRingMembership_11 hloc m)
          (hMem_2 m _ (wMemLocalRing Y b q (chartMembership Y b i))))
      obtain ⟨t₂, ht₂, h₂⟩ := tNotMemAsIdeal_2 (q := q)
        (fun l' : Fin s => smoothTransitionLog z a m * D m (aevalInProof_9 Y₀ g d b₀ l') / aevalInProof_9 Y₀ g d b₀ l)
        (aevalMemLocalRing hloc (D m) m (hD m) (hMem_2 m))
      refine ⟨t₁ * t₂, mulNotMemAsIdeal_3 ht₁ ht₂, ?_⟩
      have hE : ∀ y ∈ Y.chartImpl b,
          (((t₁ * t₂ : Y.chartImpl b) : K) • smoothTransitionLog z a m • D m) y ∈ Y.chartImpl b := by
        refine chartMembership_17 _ fun i => ?_
        have e : (((t₁ * t₂ : Y.chartImpl b) : K) • smoothTransitionLog z a m • D m) (Y.x i / Y.x b) =
            (t₂ : K) * ((t₁ : K) * (smoothTransitionLog z a m * D m (Y.x i / Y.x b))) := by
          simp only [Derivation.smul_apply, smul_eq_mul, MulMemClass.coe_mul]; ring
        rw [e]
        exact mul_mem t₂.2 (h₁ i)
      have rEqZero := aevalNeZero_50 hloc
      rw [hvImpl, derivationCarrier, Fin.cons_succ, Prod.smul_mk]
      refine submoduleChartIffChart_5.mpr ⟨hE, submoduleChartMembership _ hE fun l' => ?_, ?_⟩
      · have e : (((t₁ * t₂ : Y.chartImpl b) : K) • smoothTransitionLog z a m • D m) (aevalInProof_9 Y₀ g d b₀ l') =
            ((t₁ : K) * ((t₂ : K) * (smoothTransitionLog z a m * D m (aevalInProof_9 Y₀ g d b₀ l') /
              aevalInProof_9 Y₀ g d b₀ l))) * aevalInProof_9 Y₀ g d b₀ l := by
          simp only [Derivation.smul_apply, smul_eq_mul, MulMemClass.coe_mul]
          field_simp
        rw [e]
        exact (submoduleChart_2 Y₀ Y g d b₀ b).smul_mem ⟨_, mul_mem t₁.2 (h₂ l')⟩
          (Submodule.subset_span ⟨l, rfl⟩)
      · have e : ((t₁ * t₂ : Y.chartImpl b) : K) • -(smoothTransitionLog z a m * D m (Y.x b) / Y.x b) +
            (((t₁ * t₂ : Y.chartImpl b) : K) • smoothTransitionLog z a m • D m) (Y.x b) / Y.x b = 0 := by
          simp only [Derivation.smul_apply, smul_eq_mul]; ring
        rw [e]
        exact zero_mem _
  · obtain ⟨E, c⟩ := w
    obtain ⟨hEcImpl, hELeJ, squarefreeInProof_10⟩ := submoduleChartIffChart_5.mp hw
    refine Fin.cases ?_ (fun m => ?_) m
    · rw [(hrepr E c).1]
      exact wMemLocalRing Y b q squarefreeInProof_10
    · rw [(hrepr E c).2 m]
      unfold smoothTransitionLog
      split_ifs with ham
      · exact localRingMembership_6 hloc E hEcImpl hELeJ m ham
      · rw [div_one]
        exact localRingMembership_12 E hEcImpl (hloc.1 m).1

end Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory
