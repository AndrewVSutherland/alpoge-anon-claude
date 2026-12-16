import P.ArithmeticHyperbolicity.BranchedCovers.Algebraic

namespace Arithmetic.MilnorWood.CoversAndRothBounds

open Arithmetic.V.SchemeSetting

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma xMemAsIdeal_2 {A : Subalgebra k K} (q : PrimeSpectrum A) {x : K} (hx : x ∈ A) :
    x ∈ asIdealInProof A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simpa using hx⟩

private lemma addMemAsIdeal {A : Subalgebra k K} (q : PrimeSpectrum A) {x y : K}
    (hx : x ∈ asIdealInProof A q) (hy : y ∈ asIdealInProof A q) : x + y ∈ asIdealInProof A q := by
  obtain ⟨s, hs, hsx⟩ := hx
  obtain ⟨t, ht, intermediateFieldAdjoin_54⟩ := hy
  refine ⟨s * t, fun h => (q.isPrime.mem_or_mem h).elim hs ht, ?_⟩
  have h : ((s * t : A) : K) * (x + y) = (t : K) * ((s : K) * x) + (s : K) * ((t : K) * y) := by
    push_cast
    ring
  rw [h]
  exact A.add_mem (A.mul_mem t.2 hsx) (A.mul_mem s.2 intermediateFieldAdjoin_54)

private lemma mulMemAsIdeal {A : Subalgebra k K} (q : PrimeSpectrum A) {a x : K} (ha : a ∈ A)
    (hx : x ∈ asIdealInProof A q) : a * x ∈ asIdealInProof A q := by
  obtain ⟨s, hs, hsx⟩ := hx
  exact ⟨s, hs, by rw [mul_left_comm]; exact A.mul_mem ha hsx⟩

private lemma valueNeZero_153 {A : Subalgebra k K} (q : PrimeSpectrum A) {s : A}
    (hs : s ∉ q.asIdeal) : (s : K) ≠ 0 := fun h =>
  hs (by rw [show s = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)

private lemma sNotMemAsIdeal_2 (hA : SubalgebraFormallySmoothCondition) {A : Subalgebra k K}
    (q : PrimeSpectrum A) {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ asIdealInProof A q) :
    ∃ s : A, s ∉ q.asIdeal ∧ ∀ i, f i ∈ localizationAwayMap A s := by
  classical
  choose b hb hbf using hf
  have hprodImpl : (∏ i, b i) ∉ q.asIdeal := fun h => by
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hb i hi
  refine ⟨∏ i, b i, hprodImpl, fun i => ?_⟩
  refine ((hA k K A _ (∏ i, b i).2 (valueNeZero_153 q hprodImpl)).1 (f i)).2 ⟨1, ?_⟩
  rw [pow_one, ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i), Subalgebra.coe_mul,
    mul_comm ((b i : A) : K), mul_assoc]
  exact A.mul_mem (SetLike.coe_mem _) (hbf i)

private lemma kaehlerDifferentialIdentity_19 {S : Subalgebra k K} {n : ℕ} (z : Fin n → K)
    {T : Set K} (hTS : Algebra.adjoin k T ≤ S)
    (hT : ∀ t ∈ T, ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
      KaehlerDifferential.D k K t = ∑ i, c i • KaehlerDifferential.D k K (z i))
    {x : K} (hx : x ∈ Algebra.adjoin k T) : ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
      KaehlerDifferential.D k K x = ∑ i, c i • KaehlerDifferential.D k K (z i) := by
  induction hx using Algebra.adjoin_induction with
  | mem t ht => exact hT t ht
  | algebraMap r => exact ⟨0, fun _ => S.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hComputableGt⟩ := hx
    obtain ⟨c', hc', hHc_8⟩ := hy
    exact ⟨c + c', fun i => S.add_mem (hc i) (hc' i), by
      simp [hComputableGt, hHc_8, add_smul, Finset.sum_add_distrib]⟩
  | mul x y hxm hymImpl hx hy =>
    obtain ⟨c, hc, hComputableGt⟩ := hx
    obtain ⟨c', hc', hHc_8⟩ := hy
    refine ⟨fun i => x * c' i + y * c i,
      fun i => S.add_mem (S.mul_mem (hTS hxm) (hc' i)) (S.mul_mem (hTS hymImpl) (hc i)), ?_⟩
    rw [Derivation.leibniz, hComputableGt, hHc_8, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_smul, mul_smul, mul_smul]

theorem finiteTypeSubalgebra : ArithmeticConditionCondition_83 := by
  intro hA k K _ _ _ n d y A q z a hfg hL
  classical
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨G, hG⟩ := hfg
  have hCoeffMemL : ∀ x ∈ A, x ∈ asIdealInProof A q := fun x hx => xMemAsIdeal_2 q hx
  have encodeInProof_10 : ∀ g : G, (g : K) ∈ A := fun g => hG ▸ Algebra.subset_adjoin g.2
  choose c hAlgebraMapLeT hComputableGt using fun g : G => hL.span g (hCoeffMemL _ (encodeInProof_10 g))
  let m : Fin n → K := fun i => (∏ j ∈ Finset.univ.erase i, z j) / z i
  let J : Fin n → Ideal A := fun i =>
    { carrier := {x | (x : K) * m i ∈ asIdealInProof A q}
      add_mem' := fun {x y} hx hy => by
        simpa only [Set.mem_ofPred_eq, Subalgebra.coe_add, add_mul] using addMemAsIdeal q hx hy
      zero_mem' := by simpa using hCoeffMemL 0 A.zero_mem
      smul_mem' := fun r x hx => by
        simpa only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, mul_assoc] using
          mulMemAsIdeal q r.2 hx }
  choose rangeEqTop submoduleSpanInProof_54 using fun i => IsNoetherian.noetherian (J i)
  have hAsIdealIdentity_5 : ∀ i, ∀ g ∈ rangeEqTop i, (g : K) / z i ∈ asIdealInProof A q := fun i g hg => by
    have hgJ : g ∈ J i := submoduleSpanInProof_54 i ▸ Ideal.subset_span hg
    exact hL.coprime i g (hCoeffMemL _ g.2) (by rw [mul_div_assoc]; exact hgJ)
  obtain ⟨l, hl, uniformPoints_2, hMatrixBound, hmono⟩ := hL.monomial
  let f : Fin n ⊕ (G × Fin n) ⊕ (Σ i, rangeEqTop i) ⊕ Fin d ⊕ Bool → K :=
    Sum.elim z (Sum.elim (fun p => c p.1 p.2) (Sum.elim (fun p => (p.2 : K) / z p.1)
      (Sum.elim (fun j => y j / y l) fun b => cond b
        (completionIdentity (fun j => y j / y l) / ∏ i, z i ^ a i) ((∏ i, z i ^ a i) / completionIdentity fun j => y j / y l))))
  have hf : ∀ x, f x ∈ asIdealInProof A q := by
    rintro (i | ⟨g, i⟩ | ⟨i, g⟩ | j | (_ | _))
    · exact (hL.mem i).1
    · exact hAlgebraMapLeT g i
    · exact hAsIdealIdentity_5 i g g.2
    · exact uniformPoints_2 j
    · exact hmono
    · exact hMatrixBound
  obtain ⟨s, hsq, hs⟩ := sNotMemAsIdeal_2 hA q f hf
  have hs0 : (s : K) ≠ 0 := valueNeZero_153 q hsq
  have hMem_22 := (hA k K A s s.2 hs0).1
  have hASImpl : ∀ x ∈ A, x ∈ localizationAwayMap A s := fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  have hinv : (s : K)⁻¹ ∈ localizationAwayMap A s := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hspanA : ∀ x ∈ A, ∃ e : Fin n → K, (∀ i, e i ∈ localizationAwayMap A s) ∧
      KaehlerDifferential.D k K x = ∑ i, e i • KaehlerDifferential.D k K (z i) := by
    intro x hx
    rw [← hG] at hx
    refine kaehlerDifferentialIdentity_19 z (by rw [hG]; exact fun x hx => hASImpl x hx)
      (fun t ht => ⟨c ⟨t, ht⟩, fun i => hs (.inr (.inl (⟨t, ht⟩, i))), hComputableGt ⟨t, ht⟩⟩) hx
  refine ⟨s, hsq, ⟨fun i => ⟨hs (.inl i), (hL.mem i).2⟩, fun w hw => ?_, fun i w hw hwmImpl => ?_,
    ⟨l, hl, fun j => hs (.inr (.inr (.inr (.inl j)))), hs (.inr (.inr (.inr (.inr true)))),
      hs (.inr (.inr (.inr (.inr false))))⟩⟩⟩
  · refine kaehlerDifferentialIdentity_19 z le_rfl ?_ hw
    rintro t (rfl | ht)
    · obtain ⟨e, he, hLeNatDegreeOfMemSuppIdentity⟩ := hspanA s s.2
      refine ⟨fun i => -((s : K)⁻¹ ^ 2) * e i,
        fun i => mul_mem (neg_mem (pow_mem hinv 2)) (he i), ?_⟩
      rw [Derivation.leibniz_inv, hLeNatDegreeOfMemSuppIdentity, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm
    · exact hspanA t ht
  · obtain ⟨e, he⟩ := (hMem_22 w).1 hw
    obtain ⟨e', heImpl⟩ := (hMem_22 _).1 hwmImpl
    have hMem_23 : (s : K) ^ (e + e') * w ∈ A := by
      rw [pow_add, mul_comm ((s : K) ^ e), mul_assoc]
      exact A.mul_mem (A.pow_mem s.2 e') he
    let u : A := ⟨(s : K) ^ (e + e') * w, hMem_23⟩
    have hu : u ∈ J i := by
      show (s : K) ^ (e + e') * w * m i ∈ asIdealInProof A q
      refine hCoeffMemL _ ?_
      have h : (s : K) ^ (e + e') * w * m i =
          (s : K) ^ e * ((s : K) ^ e' * (w * (∏ j ∈ Finset.univ.erase i, z j) / z i)) := by
        simp only [m]
        ring
      rw [h]
      exact A.mul_mem (A.pow_mem s.2 e) heImpl
    rw [← submoduleSpanInProof_54 i] at hu
    have key : ∀ x ∈ Ideal.span (rangeEqTop i : Set A), (x : K) / z i ∈ localizationAwayMap A s := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact hs (.inr (.inr (.inl ⟨i, x, hx⟩)))
      | zero => simp
      | add x y _ _ hx hy => simpa only [Subalgebra.coe_add, add_div] using add_mem hx hy
      | smul r x _ hx =>
        simpa only [smul_eq_mul, Subalgebra.coe_mul, mul_div_assoc] using mul_mem (hASImpl _ r.2) hx
    have hw' : w / z i = ((s : K)⁻¹) ^ (e + e') * ((u : K) / z i) := by
      show w / z i = ((s : K)⁻¹) ^ (e + e') * ((s : K) ^ (e + e') * w / z i)
      rw [mul_div_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs0, one_pow, one_mul]
    rw [hw']
    exact mul_mem (pow_mem hinv _) (key u hu)

end Arithmetic.MilnorWood.CoversAndRothBounds
