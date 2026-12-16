import P.AbcPolynomialMethod.WittRootLifting.WittVectorCharP
import P.AbcPolynomialMethod.WittRootLifting.RootMembership

section

noncomputable section

namespace ExplicitBounds.elimIdentity_128

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Polynomial

section Roots

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] (x : η → WittVector p S)

private theorem mvPolynomialMemPow {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {b : ℕ} (hb : 0 < b) :
    MvPolynomial.aeval e (MvPolynomial.esymm (Fin N) K b) ∈ submoduleInProof_17 p K n x ((p : ℝ) / p ^ n) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  set s := Multiset.map e Finset.univ.val with hs
  have hcard : Multiset.card s = N := by simp [hs]
  rcases lt_or_ge N b with isIntegralAdjoin_72 | isIntegralAdjoin_72
  · rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (hcard ▸ isIntegralAdjoin_72)]
    simp
  have hprodImpl : (s.map fun t => X - C t).prod = ∏ i, (X - C (e i)) := by
    rw [hs, Multiset.map_map]; rfl
  have hc := Multiset.prod_X_sub_C_coeff s (k := N - b) (by omega)
  rw [hprodImpl, hcard, Nat.sub_sub_self isIntegralAdjoin_72] at hc
  obtain ⟨l, hl⟩ := he (N - b) (by omega)
  have hsbImpl : s.esymm b = (((-1) ^ b : ℤ) : S) * (x l).coeff 0 := by
    rw [← hl, hc, ← mul_assoc, Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_add,
      Even.neg_one_pow ⟨b, rfl⟩, one_mul]
  rw [hsbImpl]
  exact mulMembership_16 _ (by simpa [natDegreeBound] using monomialMemPow K x ⟨(l, 0), hn⟩)

private theorem sumMemPow {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) (a : ℕ) :
    ∑ i, e i ^ a ∈ submoduleInProof_17 p K n x (a * ((p : ℝ) / p ^ n)) := by
  have hu : 0 ≤ (p : ℝ) / p ^ n := by positivity
  suffices key : MvPolynomial.aeval e (MvPolynomial.psum (Fin N) K a) ∈
      submoduleInProof_17 p K n x (a * ((p : ℝ) / p ^ n)) by
    simpa [MvPolynomial.psum] using key
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa [MvPolynomial.psum] using mulMembership_16 (N : ℤ) (submoduleZeroMemMem p K n x)
  rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) K a ha]
  simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast]
  refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun c hc => ?_)
  · have h := mulMembership_16 ((-1) ^ (a + 1) * a) (mvPolynomialMemPow (K := K) x e hn he ha)
    push_cast at h
    refine monotoneInProof_3 p K n x ?_ h
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  · obtain ⟨hc1, hc2Impl⟩ := Finset.mem_filter.1 hc
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc1
    have hC2NeNonZeroDivisors : 0 < c.1 ∧ c.1 < a := by simpa using hc2Impl
    have h := mulMembership_16 ((-1) ^ c.1)
      (mulMemAdd (mvPolynomialMemPow (K := K) x e hn he hC2NeNonZeroDivisors.1) (ih c.2 (by omega)))
    push_cast at h
    rw [← mul_assoc] at h
    refine monotoneInProof_3 p K n x ?_ h
    have h1 : (1 : ℝ) + c.2 ≤ a := by exact_mod_cast (by omega : 1 + c.2 ≤ a)
    nlinarith [mul_nonneg (sub_nonneg.2 h1) hu]

variable (K n) in
private def submoduleInProof_348 {N : ℕ} (e : Fin N → S) (γ : ℝ) : Submodule K (Fin N → S) :=
  Submodule.span K {f | ∃ (a : ℕ) (s : S), s ∈ submoduleInProof_17 p K n x (γ - a * ((p : ℝ) / p ^ n)) ∧
    f = fun i => e i ^ a * s}

private theorem monotoneSubmodule_3 {N : ℕ} (e : Fin N → S) : Monotone (submoduleInProof_348 K n x e) := by
  intro a b hab
  refine Submodule.span_mono ?_
  rintro f ⟨c, s, hs, rfl⟩
  exact ⟨c, s, monotoneInProof_3 p K n x (by linarith) hs, rfl⟩

private theorem submoduleMembership_57 {N : ℕ} (e : Fin N → S) : (1 : Fin N → S) ∈ submoduleInProof_348 K n x e 0 :=
  Submodule.subset_span ⟨0, 1, by simpa using submoduleZeroMemMem p K n x, by funext i; simp⟩

private theorem mulMemSubmodule_8 {N : ℕ} (e : Fin N → S) {a b : ℝ} {f g : Fin N → S}
    (hf : f ∈ submoduleInProof_348 K n x e a) (hg : g ∈ submoduleInProof_348 K n x e b) :
    f * g ∈ submoduleInProof_348 K n x e (a + b) := by
  have h := Submodule.mul_mem_mul hf hg
  rw [submoduleInProof_348, submoduleInProof_348, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨c, s, hs, rfl⟩, _, ⟨d, t, ht, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨c + d, s * t, monotoneInProof_3 p K n x (le_of_eq ?_)
    (mulMemAdd hs ht), ?_⟩
  · push_cast; ring
  · funext i; simp only [Pi.mul_apply]; ring

private theorem sumMembership_33 {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {γ : ℝ} {f : Fin N → S}
    (hf : f ∈ submoduleInProof_348 K n x e γ) : ∑ i, f i ∈ submoduleInProof_17 p K n x γ := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, s, hs, rfl⟩ := hf
    have h := mulMemAdd (sumMemPow x e hn he a) hs
    rw [add_sub_cancel, Finset.sum_mul] at h
    exact h
  | zero => simp
  | add f g _ _ hf hg => simpa [Finset.sum_add_distrib] using add_mem hf hg
  | smul c f _ hf => simpa [Finset.smul_sum] using Submodule.smul_mem _ c hf

end Roots

theorem sumMemSubmodule_6 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n N : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (e : Fin N → S) {k : ℝ}
    (hn : 0 < n) (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {y : Fin N → S}
    (hy : y ∈ submoduleInProof_17 p K n (fun o : Option η => o.elim (WittVector.teichmuller p e)
      fun l => WittVector.map (Pi.constRingHom (Fin N) S) (x l)) k) :
    ∑ i, y i ∈ submoduleInProof_17 p K n x k := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  refine sumMembership_33 x e hn he ?_
  simp only [AlgHom.toLinearMap_apply, ev]
  refine LevelSubmoduleMonoLevelData.rootMembership (submoduleInProof_348 K n x e) (monotoneSubmodule_3 x e)
    (submoduleMembership_57 x e) (fun _ _ _ _ => mulMemSubmodule_8 x e)
    (fun v => (1 : Option η → ℝ) v.1.1 * natDegreeBound p v) _ ?_ Q k fun m hm => depIffSupport.1 hQ m hm
  rintro ⟨⟨_ | l, j⟩, hj⟩
  · cases j with
    | zero => exact Submodule.subset_span ⟨1, 1, monotoneInProof_3 p K n x (le_of_eq (by simp [natDegreeBound]))
        (submoduleZeroMemMem p K n x), by funext i; simp⟩
    | succ j => simp [WittVector.teichmuller_coeff_pos]
  · exact Submodule.subset_span ⟨0, _, by simpa [natDegreeBound] using monomialMemPow K x ⟨(l, j), hj⟩,
      by funext i; simp⟩

end ExplicitBounds.elimIdentity_128
