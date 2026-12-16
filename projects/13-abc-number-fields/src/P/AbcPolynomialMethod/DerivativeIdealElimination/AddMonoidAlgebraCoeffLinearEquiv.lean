import P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section
variable {d n : ℕ}

private theorem injectiveInProof_43 (l : Fin d) : Function.Injective (elimInr_7 (n := n) l) := by
  rintro ⟨⟨i, j⟩, hu⟩ ⟨⟨i', j'⟩, hvImpl⟩ h
  have hj : j = j' := congrArg (fun v : elimInr (depInProof d n) => v.1.2) h
  have hi : i = i' := Subsingleton.elim _ _
  subst hi hj
  rfl

private theorem injectiveShift (l : Fin d) (b : ProjectiveVarietiesCondition (depInProof d n)) :
    Function.Injective fun I : ProjectiveVarietiesCondition (depInProof 1 n) => b + mapDomain (elimInr_7 l) I :=
  (add_right_injective b).comp (mapDomain_injective (injectiveInProof_43 l))

private theorem mapDomainEqZero_2 {l : Fin d} (I : ProjectiveVarietiesCondition (depInProof 1 n)) {v : elimInr (depInProof d n)}
    (hvImpl : v.1.1 ≠ l) :
    mapDomain (elimInr_7 l) I v = 0 :=
  mapDomain_of_notMem_range _ _ fun ⟨_, hu⟩ => hvImpl (hu ▸ rfl)

private theorem mapDomainIff {l : Fin d} {e b : ProjectiveVarietiesCondition (depInProof d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) {I J : ProjectiveVarietiesCondition (depInProof 1 n)} :
    e + mapDomain (elimInr_7 l) J = b + mapDomain (elimInr_7 l) I ↔ e = b ∧ J = I := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩
  have off : ∀ {a : ProjectiveVarietiesCondition (depInProof d n)}, (∀ v ∈ a.support, v.1.1 ≠ l) → ∀ u, a (elimInr_7 l u) = 0 :=
    fun {a} ha u => notMem_support_iff.1 fun hu => ha _ hu rfl
  have hJImpl : J = I := by
    ext u
    have := DFunLike.congr_fun h (elimInr_7 l u)
    simpa [off he u, off hb u, mapDomain_apply_of_injective (injectiveInProof_43 l)] using this
  subst hJImpl
  exact ⟨add_right_cancel h, rfl⟩

end

section
variable {d n : ℕ}

private theorem monomialEqCoeff {K : Type} [Field K] {l : Fin d} {e b : ProjectiveVarietiesCondition (depInProof d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l) (hb : ∀ v ∈ b.support, v.1.1 ≠ l) (r : K) (R : idealMvPowerSeries K (depInProof 1 n))
    (I : ProjectiveVarietiesCondition (depInProof 1 n)) :
    (monomial e r * rename (elimInr_7 l) R).coeff (b + mapDomain (elimInr_7 l) I) =
      if e = b then r * R.coeff I else 0 := by
  conv_lhs => rw [R.as_sum]
  simp only [map_sum, rename_monomial, Finset.mul_sum, monomial_mul_monomial, coeff_sum,
      coeff_monomial,
    mapDomainIff he hb]
  by_cases getDInProof_2 : e = b
  · simp only [getDInProof_2, true_and, ite_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hI
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hI, mul_zero]
  · simp [getDInProof_2]

private theorem aEqFilter (l : Fin d) (a : ProjectiveVarietiesCondition (depInProof d n)) :
    a = a.filter (fun v => v.1.1 ≠ l) +
      mapDomain (elimInr_7 l) (comapDomain (elimInr_7 l) a (injectiveInProof_43 l).injOn) := by
  ext v
  rw [Finsupp.add_apply, filter_apply]
  by_cases hvImpl : v.1.1 = l
  · let u : elimInr (depInProof 1 n) := ⟨(0, v.1.2), v.2⟩
    have hvu : elimInr_7 l u = v := by
      obtain ⟨⟨i, j⟩, h⟩ := v
      dsimp only at hvImpl
      subst hvImpl
      rfl
    simp only [hvImpl, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [← hvu, mapDomain_apply_of_injective (injectiveInProof_43 l), comapDomain_apply]
  · simp only [hvImpl, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [mapDomainEqZero_2 _ hvImpl, add_zero]

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d n : ℕ}

private theorem singleIdentity_78 {l : Fin d} (z : ℤ) {v : elimInr (depInProof d n)} (hvImpl : v.1.1 ≠ l) :
    algebraicIndependentEqZero _ K (wittVector_2 p K (Pi.single l z)) (X v) = X v := by
  rw [algebraicIndependentEqZero, depEqCoeff, Pi.add_apply, Pt.wittVectorIdentity_4, wittVector_2, Pi.single_eq_of_ne hvImpl, Int.cast_zero, zero_add, aevalIdentity,
    WittVector.coeff_mk]
  split_ifs with h
  · rfl
  · exact absurd v.2 h

private theorem singleEqMonomial {l : Fin d} (z : ℤ) {e : ProjectiveVarietiesCondition (depInProof d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (r : K) : algebraicIndependentEqZero _ K (wittVector_2 p K (Pi.single l z)) (monomial e r) = monomial e r := by
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, map_finsuppProd]
  congr 1
  exact Finsupp.prod_congr fun v hvImpl => by rw [map_pow, singleIdentity_78 z (he v hvImpl)]

private theorem singleEqRename (l : Fin d) (z : ℤ) (R : idealMvPowerSeries K (depInProof 1 n)) :
    algebraicIndependentEqZero _ K (wittVector_2 p K (Pi.single l z)) (rename (elimInr_7 l) R) =
      rename (elimInr_7 l) (algebraicIndependentEqZero _ K (wittVector_2 p K fun _ => z) R) := by
  have key : (algebraicIndependentEqZero (depInProof d n) K (wittVector_2 p K (Pi.single l z))).comp (rename (elimInr_7 (n := n) l)) =
      (rename (elimInr_7 (n := n) l)).comp (algebraicIndependentEqZero (depInProof 1 n) K (wittVector_2 p K fun _ => z)) := by
    refine algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, algebraicIndependentEqZero, algebraicIndependentEqZero, depEqCoeff, depEqCoeff]
    have hw : WittVector.map (rename (elimInr_7 (n := n) l) :
        idealMvPowerSeries K (depInProof 1 n) →ₐ[K] idealMvPowerSeries K (depInProof d n)).toRingHom
        ((Pt.map (C : K →+* idealMvPowerSeries K (depInProof 1 n)) (wittVector_2 p K fun _ => z) + aevalIdentity p (depInProof 1 n) K :
            Pt p (Fin 1) _) u.1.1) =
        (Pt.map (C : K →+* idealMvPowerSeries K (depInProof d n)) (wittVector_2 p K (Pi.single l z)) + aevalIdentity p (depInProof d n) K :
            Pt p (Fin d) _) l := by
      rw [Pi.add_apply, Pi.add_apply, map_add, Pt.wittVectorIdentity_4, Pt.wittVectorIdentity_4, wittVector_2, wittVector_2, map_intCast,
          Pi.single_eq_same]
      congr 1
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff, aevalIdentity, aevalIdentity, WittVector.coeff_mk, WittVector.coeff_mk]
      split_ifs with h
      · exact rename_X (elimInr_7 l) _
      · exact map_zero (rename (elimInr_7 (n := n) l))
    exact (congrArg (fun w => WittVector.coeff w u.1.2) hw).symm.trans (WittVector.map_coeff _ _ _)
  exact DFunLike.congr_fun key R

end

theorem addMonoidAlgebraCoeffLinearEquiv : PrimeSupportCondition := by
  intro p _ K _ d n l b hb
  let c : idealMvPowerSeries K (depInProof d n) →ₗ[K] idealMvPowerSeries K (depInProof 1 n) :=
    (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
      Finsupp.lcomapDomain (fun I : ProjectiveVarietiesCondition (depInProof 1 n) => b + mapDomain (elimInr_7 l) I)
          (injectiveShift l b) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
  refine ⟨c, fun Q I => rfl, fun Q z => ?_⟩
  have hc : ∀ (e : ProjectiveVarietiesCondition (depInProof d n)), (∀ v ∈ e.support, v.1.1 ≠ l) → ∀ (r : K) (R : idealMvPowerSeries K (depInProof 1 n)),
      c (monomial e r * rename (elimInr_7 l) R) =
        if e = b then r • R else 0 := by
    intro e he r R
    refine MvPolynomial.ext _ _ fun I => ?_
    change (monomial e r * rename (elimInr_7 l) R).coeff (b + mapDomain (elimInr_7 l) I) = _
    rw [monomialEqCoeff he hb]
    split_ifs
    · rw [coeff_smul, smul_eq_mul]
    · rfl
  induction Q using MvPolynomial.induction_on' with
  | monomial a r =>
    have ha := aEqFilter l a
    have hoff : ∀ v ∈ (a.filter fun v => v.1.1 ≠ l).support, v.1.1 ≠ l := by
      intro v hvImpl
      rw [support_filter, Finset.mem_filter] at hvImpl
      exact hvImpl.2
    have hmonImpl : monomial a r = monomial (a.filter fun v => v.1.1 ≠ l) r *
        rename (elimInr_7 l) (monomial (comapDomain (elimInr_7 l) a (injectiveInProof_43 l).injOn)
            1) := by
      rw [rename_monomial, monomial_mul_monomial, mul_one, ← ha]
    rw [hmonImpl, map_mul, singleEqMonomial z hoff, singleEqRename, hc _ hoff, hc _ hoff]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]
  | add Q R hQ hR => rw [map_add, map_add, hQ, hR, map_add, map_add]

end Arithmetic.WittCoordinateVanishing

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem qEqZero_11 {Q : idealMvPowerSeries K (depInProof 1 n)} {y : Pt p (Fin 1) K} {θ : ℝ}
    (hθ : 0 < θ)
    (hQ : Q ∈ submoduleDep p _ K 1 0) (hy : Q ∈ submoduleDep_4 _ K y 1 θ) : Q = 0 := by
  have hC : Q = C (Q.coeff 0) := by
    refine totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff _ _).2 fun a ha v => ?_)
    by_contra hvImpl
    have h1 := depIffSupport.1 hQ a ha
    have h2 : (a v : ℝ) * natDegreeBound p v ≤ asIdealEqP p 1 a := by
      rw [asIdealEqP, Finsupp.weight_apply, Finsupp.sum]
      have hmem : v ∈ a.support := Finsupp.mem_support_iff.2 hvImpl
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun i => a i • ((1 : Fin 1 → ℝ) i.1.1 * natDegreeBound p i)) (fun i _ => ?_) hmem)
      · simp [nsmul_eq_mul]
      · exact nsmul_nonneg (by simpa using (valuePos_16 (p := p) i).le) _
    have h3 : 0 < (a v : ℝ) * natDegreeBound p v :=
      mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hvImpl)) (valuePos_16 v)
    linarith
  have h0 := (depEqZero_2.1 hy) 0 (by simpa [asIdealEqP] using hθ.le)
  rw [depEqOne, Module.End.one_apply, hC, ev, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply] at h0
  rw [hC, h0, C_0]

private theorem powMemDep_4 {ι : Type} {dep : ι → ℕ} {Q : idealMvPowerSeries K dep} {γ : ℝ}
    (h : Q ∈ submoduleDep p dep K 1 γ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ submoduleDep p dep K 1 (k * γ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mulMemDep ih h

private theorem powMemSubmoduleDep_5 {ι : Type} {dep : ι → ℕ} {Q : idealMvPowerSeries K dep} {θ : ℝ}
    (h : Q ∈ submoduleDep_7 p dep K 1 θ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ submoduleDep_7 p dep K 1 (k * θ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mulMemDep_6 ih (depIffSupport_3.2 fun a ha => (depIffSupport_5.1 h a ha).le)

theorem leRflCastNonneg : FactorialConditionCondition_2 := by
  intro hZImpl hI hL n M p _ hB K _ _ _ θ Q hθ hQ hspecInProof
  have hg0 : ∀ i, (0 : ℤ) ≤ (0 : Fin 1 → ℤ) i ∧ (0 : Fin 1 → ℤ) i ≤ arithmeticExplicitInequalities 1 n M := fun _ =>
    ⟨le_rfl, Nat.cast_nonneg _⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (elimInr (depInProof 1 0)) := ⟨fun v => Nat.not_lt_zero _ v.2⟩
    refine qEqZero_11 hθ (depIffSupport.2 fun a _ => ?_) (hspecInProof 0 hg0)
    rw [Subsingleton.elim a 0]
    simp [asIdealEqP]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact qEqZero_11 hθ (by simpa using hQ) (hspecInProof 0 hg0)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_contra hAevalGtElim
  set N : ℝ := 2 * ((m : ℝ) + 1) with hN
  have inlInr : 0 < N := by positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨i, hi⟩ : ∃ i : ℕ, N * M + 3 ≤ i * θ / N := by
    refine ⟨⌈(N * M + 3) * N / θ⌉₊, ?_⟩
    rw [le_div_iff₀ inlInr, ← div_le_iff₀ hθ]
    exact Nat.le_ceil _
  set x : ℝ := i * θ / N with hx
  have isIntegralInProof_183 : N * x = i * θ := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := by linarith [show (0 : ℝ) ≤ N * M by positivity]
  have hi1 : 1 ≤ i := by
    by_contra h
    have : i = 0 := by omega
    rw [hx, this] at hi
    simp at hi
    linarith [show (0 : ℝ) ≤ N * M by positivity]
  set δ := ⌊x⌋₊ with hδ
  set γ := ⌈(M : ℝ) * (i * θ)⌉₊ with hγ
  obtain ⟨e, he⟩ : ∃ e, e = 2 * (m + 1) * M + 1 := ⟨_, rfl⟩
  have heR : (e : ℝ) = N * M + 1 := by rw [he, hN]; push_cast; ring
  have hdmemInProof : (δ : ℝ) ≤ x := Nat.floor_le hx0
  have hDistEqTransLe : x - 1 < δ := Nat.sub_one_lt_floor x
  have hSubMemIdeal_2 : (M : ℝ) * (i * θ) ≤ γ := Nat.le_ceil _
  have vecMulVecInProof : (γ : ℝ) < M * (i * θ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hδ1 : 0 < δ := Nat.le_floor (by push_cast; linarith [show (0 : ℝ) ≤ N * M by positivity])
  have hLe_74 : δ ≤ γ := by
    have h1 : x ≤ N * x := le_mul_of_one_le_left hx0
        (by rw [hN]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have h2 : i * θ ≤ (M : ℝ) * (i * θ) := le_mul_of_one_le_left (by positivity) hM1
    exact_mod_cast hdmemInProof.trans (h1.trans (isIntegralInProof_183.le.trans (h2.trans hSubMemIdeal_2)))
  have hNumberFieldEqBy : γ + 1 ≤ e * δ := by
    have h1 : (e : ℝ) * (x - 1) < e * δ := mul_lt_mul_of_pos_left hDistEqTransLe (by rw [heR]; positivity)
    have h2 : (e : ℝ) * (x - 1) = M * (i * θ) + x - (N * M + 1) := by rw [heR, ← isIntegralInProof_183]; ring
    have : ((γ + 1 : ℕ) : ℝ) < (e * δ : ℕ) := by push_cast; linarith
    exact_mod_cast this.le
  have hBe : arithmeticExplicitInequalities 1 (m + 1) M = m.factorial * e ^ (m + 1) := by simp [arithmeticExplicitInequalities, he]
  have hp : (1 * m).factorial * e ^ (1 * m) ≤ p := by
    rw [one_mul]
    refine le_trans ?_ (hBe ▸ hB).le
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hQi : Q ^ i ∈ submoduleDep p _ K 1 (γ : ℝ) := by
    refine depIffSupport.2 fun a ha => (depIffSupport.1 (powMemDep_4 hQ hi1) a ha).trans ?_
    calc (i : ℝ) * (M * θ) = M * (i * θ) := by ring
      _ ≤ γ := hSubMemIdeal_2
  obtain ⟨ρ, R, hρ, hR0Impl, hRs, hNsmulMemIdentity, hDegreeLeMul⟩ :=
    hZImpl p K 1 m (Q ^ i) γ δ e (pow_ne_zero _ hAevalGtElim) hQi hδ1 hLe_74 hNumberFieldEqBy hp
  refine hR0Impl (hL p K m (arithmeticExplicitInequalities 1 (m + 1) M) (ρ * δ) R hB (by positivity) hRs ?_ fun ω hω => ?_)
  · refine depIffSupport.2 fun a ha => (depIffSupport.1 hDegreeLeMul a ha).trans ?_
    have hMulIdentity_197 : γ ≤ e * δ := by omega
    have : γ * (1 * m).factorial * e ^ (1 * m) * ρ ≤ arithmeticExplicitInequalities 1 (m + 1) M * (ρ * δ) := by
      rw [hBe, one_mul]
      calc γ * m.factorial * e ^ m * ρ ≤ e * δ * m.factorial * e ^ m * ρ := by gcongr
        _ = m.factorial * e ^ (m + 1) * (ρ * δ) := by ring
    exact_mod_cast this
  ·
    set q := RingHom.ker (ev K (depInProof 1 (m + 1)) (wittVector_2 p K ω)) with hq
    have hSubmoduleDepEqBy_10 : Q ^ i ∈ submoduleDep_4 _ K (wittVector_2 p K ω) 1 (i * θ) := by
      refine Submodule.mem_comap.2 ?_
      rw [AlgHom.toLinearMap_apply, map_pow]
      exact powMemSubmoduleDep_5 (Submodule.mem_comap.1 (hspecInProof ω hω)) hi1
    have valuationSubringInProof_116 : ∀ c : ℝ, c ≤ i * θ → idealDep p c (Q ^ i) ≤ q := by
      intro c hc
      refine Ideal.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact RingHom.mem_ker.2 ((depEqZero_2.1 hSubmoduleDepEqBy_10) I (hI.trans hc))
    have hc : ((2 * (((1 : ℕ) : ℝ) * m) + 1) * δ : ℝ) + δ ≤ i * θ := by
      have h1 := mul_le_mul_of_nonneg_left hdmemInProof inlInr.le
      calc _ = N * δ := by rw [hN]; push_cast; ring
        _ ≤ N * x := h1
        _ = i * θ := isIntegralInProof_183
    have hix := hI p K 1 (m + 1) q (Q ^ i) R _ δ ρ hρ (valuationSubringInProof_116 _ hc) hNsmulMemIdentity
    exact depEqZero_2.2 fun I hI' => RingHom.mem_ker.1 (hix I hI')

end Arithmetic.WittCoordinateVanishing

end

end
