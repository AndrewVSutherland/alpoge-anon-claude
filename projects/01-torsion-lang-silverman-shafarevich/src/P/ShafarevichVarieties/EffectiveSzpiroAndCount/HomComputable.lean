import P.ShafarevichVarieties.EffectiveSzpiroAndCount.HeightTransfer
import P.ShafarevichVarieties.SmallHeightTwists.FinsuppAntidiagEvalEq

set_option autoImplicit false

open MvPolynomial Module SmoothHypersurfaces.SpanBoundArithmeticActionCondition

namespace SmoothHypersurfaces.EffectiveFormImpl
namespace submonoidInProof_8

theorem finrankLeNcard (n d : ℕ) : (finsuppAntidiagUniv n d).card ≤ (d + 1) ^ n := by
  have h := Finset.card_le_card_of_injOn (s := finsuppAntidiagUniv n d) (t := Fintype.piFinset fun _ : Fin n => Finset.range (d + 1))
    (fun α => (α : Fin n → ℕ)) (fun α hα => by
      have h1 := (Finset.mem_finsuppAntidiag.1 (Finset.mem_coe.1 hα)).1
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_))
      rw [← h1]
      exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    fun α _ β _ h => DFunLike.coe_injective h
  rwa [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ, Fintype.card_fin] at h

theorem evalLeUniv_2 {n m : ℕ} {P : addSubmonoidInProof n} (hP : P.IsHomogeneous m) {B : ℝ} (constantZeroImpl : 0 ≤ B) (hB : ∀ α, ‖P.coeff α‖ ≤ B)
    {x : Fin n → ℂ} (hx : ∀ a, ‖x a‖ ≤ 1) : ‖eval x P‖ ≤ ((m + 1) ^ n : ℕ) * B := by
  rw [eval_eq']
  have h1 : ‖∑ α ∈ P.support, P.coeff α * ∏ i, x i ^ α i‖ ≤ ∑ _α ∈ P.support, B := by
    refine norm_sum_le_of_le _ fun α _ => ?_
    rw [norm_mul, norm_prod]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hB α)
    refine (Finset.prod_induction _ (fun t : ℝ => 0 ≤ t ∧ t ≤ 1)
      (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) ⟨zero_le_one, le_rfl⟩
      fun i _ => ⟨norm_nonneg _, ?_⟩).2
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hx i)
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_trans (Finset.card_le_card fun α hα => ?_) (finrankLeNcard n m))) constantZeroImpl)
  have : ∑ i, α i = m := by
    rw [← hP (mem_support_iff.1 hα), Finsupp.weight_apply, Finsupp.sum_fintype] <;> simp
  exact Finset.mem_finsuppAntidiag.2 ⟨this, Finset.subset_univ _⟩

theorem low (ilImpl : CharZeroValuationSubringCondition) {n d D : ℕ} (e : MvPolynomialCertIsHomogeneousData n d) {L : Type} [Field L] [CharZero L] {F : MvPolynomial (Fin n) L}
    (hom : F.IsHomogeneous d) (idealInProof_6 : ∀ ψ, IsIntegral ℤ (val F ψ)) (D0Impl : 0 < D) {l : Fin e.s} {z : L} (existsEqNegOfNatSmul : IsIntegral ℤ z)
    (hz : (D : L) = val F (e.φ l) * z) (O : ValuationSubring L) : NumberFieldAddSubmonoidCondition O D F := by
  rintro x hXMemValuationSubring ⟨i, hi⟩
  have io : ∀ y : L, IsIntegral ℤ y → y ∈ O := fun y h =>
    (ilImpl.1 L 1 y one_pos).2 ⟨0, by rwa [pow_zero, one_mul]⟩ O (by rw [Nat.cast_one, map_one])
  have q := congrArg (fun P => O.valuation (eval x P)) (e.cert L F hom l i)
  simp only [map_mul, map_pow, eval_C, eval_X, hi, one_pow, mul_one, map_sum] at q
  by_contra g
  have s := O.valuation.map_sum_lt (s := Finset.univ)
    (f := fun j => eval x (map (val F) (e.G l i j)) * eval x (pderiv j F))
    ((_root_.map_ne_zero O.valuation).2 (Nat.cast_ne_zero.2 D0Impl.ne' : (D : L) ≠ 0)) fun j _ => by
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2
        (eval_mem (fun a _ => by rw [coeff_map]; exact io _ (idealInProof_6 _)) hXMemValuationSubring))).trans_lt (not_le.1 fun a => g ⟨j, a⟩)
  rw [← q, hz, map_mul] at s
  exact s.not_ge (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (io z existsEqNegOfNatSmul)))

theorem addNotMemInsert {n d r : ℕ} (d2 : 2 ≤ d) (e : MvPolynomialCertIsHomogeneousData n d) {P : addSubmonoidInProof n} (hom : P.IsHomogeneous d) {B T : ℝ} (B1Impl : 1 ≤ B)
    (co : ∀ α, ‖P.coeff α‖ ≤ B) {l : Fin e.s}
    (h₂ : ∀ i j (x : Fin n → ℂ), (∀ a, ‖x a‖ ≤ 1) → ‖eval x (map (val P) (e.G l i j))‖ ≤ B)
    (hD : 1 ≤ ‖val P (e.φ l)‖ * B ^ r) (hT : (n + 1) * B ^ (r + 1) ≤ T) : EqvMvPolynomialCondition d T P := by
  have constantZeroImpl : 0 ≤ B := zero_le_one.trans B1Impl
  have hPowEqLeMulOfOneLeLeft : B ^ (r + 1) ≤ (n + 1) * B ^ (r + 1) :=
    le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left n.cast_nonneg)
  have powerSeries : 0 ≤ T := le_trans (by positivity) hT
  refine ⟨fun α => (co α).trans ((le_self_pow₀ B1Impl r.succ_ne_zero).trans (hPowEqLeMulOfOneLeLeft.trans hT)),
    evalLeUniv (fun j => hom.pderiv) (by omega) powerSeries fun x i x1 xiImpl => ?_⟩
  have q := congrArg (eval x) (e.cert ℂ P hom l i)
  simp only [map_mul, map_pow, eval_C, eval_X, xiImpl, one_pow, mul_one, map_sum] at q
  have s : ‖val P (e.φ l)‖ ≤ ∑ _j : Fin n, B * ‖fun j => eval x (pderiv j P)‖ := by
    rw [q]
    refine norm_sum_le_of_le _ fun j _ => (norm_mul_le _ _).trans (mul_le_mul (h₂ i j x x1) ?_ (norm_nonneg _) constantZeroImpl)
    exact norm_le_pi_norm (fun j => eval x (pderiv j P)) j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  refine hD.trans ((mul_le_mul_of_nonneg_right s (by positivity)).trans ?_)
  have t0 := mul_nonneg (pow_nonneg constantZeroImpl (r + 1)) (norm_nonneg fun j => eval x (pderiv j P))
  rw [pow_succ] at t0 ⊢
  linarith

theorem sMemEval (constantCoeffEqAdd : MvPolynomialIsHomogeneousCondition_3) (ilImpl : CharZeroValuationSubringCondition) {n d c : ℕ} (d2 : 2 ≤ d) (e : MvPolynomialCertIsHomogeneousData n d) (c0 : 1 ≤ c)
    (h : ∀ (P : addSubmonoidInProof n) (M : ℝ), 1 ≤ M → (∀ α, ‖P.coeff α‖ ≤ M) → ∀ l, ‖val P (e.φ l)‖ ≤ c * M ^ c ∧
      ∀ i j (x : Fin n → ℂ), (∀ a, ‖x a‖ ≤ 1) → ‖eval x (map (val P) (e.G l i j))‖ ≤ c * M ^ c)
    {L : Type} [Field L] [NumberField L] (F : MvPolynomial (Fin n) L) {H M T : ℝ} (H1 : 1 ≤ H)
    (hM : M = H ^ ((finsuppAntidiagUniv n d).card * d + 1)) (hT : (n + 1) * (c * M ^ c) ^ (finrank ℚ L + 1) ≤ T)
    (hom : F.IsHomogeneous d) (smImpl : IsSmoothForm F) (sz : ∀ α, CardNatAbsCondition H (F.coeff α)) :
    ∃ b D : ℕ, 0 < b ∧ 0 < D ∧ (D : ℝ) ≤ T ∧ ∀ (L' : Type) [Field L'] [Algebra L L'],
      lamInProof d D T (map (algebraMap L L') (C ((b : L) ^ d) * F)) := by
  obtain ⟨b, b0Impl, b1Impl, b2Impl⟩ := den (by omega) hom fun α => (sz α).1
  have M1Impl : 1 ≤ M := hM ▸ one_le_pow₀ H1
  have MBImpl : M ≤ c * M ^ c := by simpa using mono M1Impl c0 c0
  have B1Impl := M1Impl.trans MBImpl
  have hPowEqLeMulOfOneLeLeft : (c * M ^ c) ^ (finrank ℚ L + 1) ≤ (n + 1) * (c * M ^ c) ^ (finrank ℚ L + 1) :=
    le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left n.cast_nonneg)
  have u0 : (b : L) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 b0Impl.ne')
  have co : ∀ (ι : L →+* ℂ) α, ‖(map ι (C ((b : L) ^ d) * F)).coeff α‖ ≤ M := fun ι α => by
    rw [coeff_map, coeff_C_mul, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, hM, pow_succ,
      pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ b.cast_nonneg b1Impl d) ((sz α).2 ι) (norm_nonneg _) (by positivity)
  have subgroupZMod_6 : IsSmoothForm (C ((b : L) ^ d) * F) := fun k _ φ x a g => by
    have z := (_root_.map_ne_zero φ).2 u0
    simp only [pderiv_C_mul, eval₂_mul, eval₂_C, mul_eq_zero, z, false_or] at a g
    exact smImpl k φ x a g
  have it : ∀ α, IsIntegral ℤ ((C ((b : L) ^ d) * F).coeff α) := fun α => by rw [coeff_C_mul]; exact b2Impl α
  have hom' := hom.C_mul ((b : L) ^ d)
  refine ⟨b, ?_⟩
  generalize C ((b : L) ^ d) * F = F' at co subgroupZMod_6 it hom' ⊢
  obtain ⟨l, finsuppStrictBound⟩ := e.ne L F' (Nat.cast_ne_zero.2 (by omega)) hom' subgroupZMod_6
  have idealInProof_6 : ∀ ψ, IsIntegral ℤ (val F' ψ) := fun ψ =>
    show eval₂ (Int.castRingHom L) (fun α => F'.coeff α) ψ ∈ integralClosure ℤ L from
      eval₂_mem (fun _ _ => intCast_mem _ _) it
  have zModMatrix := fun (B : Type) [CommRing B] (ι : L →+* B) => ((constantCoeffEqAdd n L F').2.2.2.2.2.1 B ι).2.2.2.1
  have wbImpl : ∀ ι : L →+* ℂ, ‖ι (val F' (e.φ l))‖ ≤ c * M ^ c := fun ι => by
    rw [← zModMatrix ℂ ι]
    exact (h _ M M1Impl (co ι) l).1
  obtain ⟨D, D0Impl, ⟨z, existsEqNegOfNatSmul, hz⟩, hD⟩ := idealEqLog le_rfl (idealInProof_6 _) finsuppStrictBound B1Impl wbImpl
  refine ⟨D, b0Impl, D0Impl, ?_, fun L' _ _ => ⟨fun α => ?_, ?_, fun ι => ?_⟩⟩
  · obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
    refine (hD ι).trans (le_trans ?_ (hPowEqLeMulOfOneLeLeft.trans hT))
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (wbImpl ι) (by positivity)
  · rw [coeff_map]
    exact map_isIntegral_int _ (it α)
  · haveI : CharZero L' := charZero_of_injective_algebraMap (algebraMap L L').injective
    refine low ilImpl e (hom'.map _) (fun ψ => ?_) D0Impl (l := l) (map_isIntegral_int (algebraMap L L') existsEqNegOfNatSmul) ?_
    · rw [zModMatrix]
      exact map_isIntegral_int _ (idealInProof_6 ψ)
    · rw [zModMatrix, ← map_mul, ← hz, map_natCast]
  · rw [map_map]
    refine addNotMemInsert d2 e (hom'.map _) B1Impl (fun α => (co _ α).trans MBImpl) (l := l) (h _ M M1Impl (co _) l).2 ?_ hT
    rw [zModMatrix]
    exact ((Nat.one_le_cast (α := ℝ)).2 D0Impl).trans (hD _)

theorem top (fromBlocksIdentity : SmoothHypersurfacesEffectiveForm) {n s c m k r : ℕ} {H : ℝ} (hr : 1 ≤ r) (H1 : 1 ≤ H) (hn : n ≤ s) (hk : k ≤ m) :
    (n + 1) * (c * (H ^ k) ^ c) ^ (r + 1) ≤ valuationLePow (s + 1 + (c + m * c + 1 + 1 + (c + m * c + 1) + 1) + 1) r H := by
  have H0 : 0 ≤ H := zero_le_one.trans H1
  have b0Impl : ∀ a, 0 ≤ valuationLePow a r H := fun a => H0.trans (fromBlocksIdentity a 0 r 0 0 H H hr H1).1
  have a1 : (H ^ k) ^ c ≤ valuationLePow (m * c) r H := by
    have := (fromBlocksIdentity 0 0 r 0 (m * c) H H hr H1).2.2.2.2.1
    rw [zero_add] at this
    refine le_trans ?_ this
    rw [← pow_mul]
    exact (pow_le_pow_right₀ H1 (Nat.mul_le_mul_right c hk)).trans (pow_le_pow_left₀ H0 (fromBlocksIdentity 0 0 r 0 0 H H hr H1).1 _)
  have a2 : c * (H ^ k) ^ c ≤ valuationLePow (c + m * c + 1) r H :=
    (mul_le_mul (fromBlocksIdentity 0 0 r 0 c H H hr H1).2.1 a1 (by positivity) (b0Impl _)).trans (fromBlocksIdentity c (m * c) r 0 0 H H hr H1).2.2.2.1
  generalize c + m * c + 1 = A at a2 ⊢
  have a3 : (c * (H ^ k) ^ c) ^ (r + 1) ≤ valuationLePow (A + 1 + A + 1) r H := by
    refine (pow_le_pow_left₀ (by positivity) a2 _).trans ?_
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (fromBlocksIdentity A 0 r 0 0 H H hr H1).2.2.2.2.2.1 (b0Impl _)).trans
      (fromBlocksIdentity (A + 1) A r 0 0 H H hr H1).2.2.2.1
  have a4Impl : (n : ℝ) + 1 ≤ valuationLePow (s + 1) r H :=
    le_trans (by exact_mod_cast Nat.succ_le_succ hn) (fromBlocksIdentity 0 0 r 0 (s + 1) H H hr H1).2.1
  exact (mul_le_mul a4Impl a3 (by positivity) (b0Impl _)).trans (fromBlocksIdentity (s + 1) (A + 1 + A + 1) r 0 0 H H hr H1).2.2.2.1

end submonoidInProof_8

open submonoidInProof_8 in
theorem computableMap_3 : PrimrecFactorialCondition → SmoothHypersurfacesEffectiveForm → IsHomogeneousAddSubmonoidCondition → MvPolynomialIsHomogeneousCondition_3 → CharZeroValuationSubringCondition → NumberFieldMvPolynomialCondition_83 := by
  rintro evalEqPow fromBlocksIdentity ⟨a, ha, el⟩ constantCoeffEqAdd ilImpl
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ :=
    fun {f g} hf hg => ((evalEqPow f g).2 hf hg).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ :=
    fun {f g} hf hg => ((evalEqPow f g).2 hf hg).2.1
  have finrankEqSubmodule : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ ^ g σ :=
    fun {f g} hf hg => ((evalEqPow f g).2 hf hg).2.2.1
  have one : Computable fun _ : ℕ => (1 : ℕ) := Computable.const 1
  have matrixMono : Computable fun σ : ℕ => σ := Computable.id
  have hc : Computable fun σ => (a σ + 1) ^ σ * a σ := mu (finrankEqSubmodule (ad ha one) matrixMono) ha
  have hm : Computable fun σ : ℕ => (σ + 1) ^ σ * σ + 1 := ad (mu (finrankEqSubmodule (ad matrixMono one) matrixMono) matrixMono) one
  have hA := ad (ad hc (mu hm hc)) one
  refine ⟨_, ad (ad (ad matrixMono one) (ad (ad (ad hA one) hA) one)) one, fun σ n hn d hd d2 L _ _ F H H1 hom smImpl sz => ?_⟩
  obtain ⟨e, matrixInProof_52, sumSubDistribSubEqAddNegGt, submoduleGt_4, evalIdentity⟩ := el σ n hn d hd d2
  have p1 : 1 ≤ (a σ + 1) ^ σ := Nat.one_le_pow _ _ (by omega)
  have ac : a σ ≤ (a σ + 1) ^ σ * a σ := Nat.le_mul_of_pos_left _ p1
  have hk : (finsuppAntidiagUniv n d).card * d + 1 ≤ (σ + 1) ^ σ * σ + 1 := Nat.succ_le_succ (Nat.mul_le_mul ((finrankLeNcard n d).trans
    ((Nat.pow_le_pow_left (Nat.succ_le_succ hd) n).trans (Nat.pow_le_pow_right (by omega) hn))) hd)
  refine sMemEval constantCoeffEqAdd ilImpl d2 e (c := (a σ + 1) ^ σ * a σ) (by omega) (fun P M M1Impl co l => ⟨?_, fun i j x hx => ?_⟩) F H1 rfl
    (top fromBlocksIdentity finrank_pos H1 hn hk) hom smImpl sz
  · exact (evalIdentity P M M1Impl co l).1.trans (mono M1Impl ac ac)
  · refine (evalLeUniv_2 ((submoduleGt_4 l i j).map (val P)) (B := a σ * M ^ a σ) (by positivity) (fun β => ?_) hx).trans ?_
    · rw [coeff_map]
      exact (evalIdentity P M M1Impl co l).2 i j β
    · rw [← mul_assoc, ← Nat.cast_mul]
      exact mono M1Impl (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (by omega) n).trans
        (Nat.pow_le_pow_right (by omega) hn))) ac

end SmoothHypersurfaces.EffectiveFormImpl
