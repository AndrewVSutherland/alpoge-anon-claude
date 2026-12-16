import P.PointedCurveHeights.MarkedCurveCells.TableLinear

noncomputable section

open MvPolynomial Arithmetic.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable
open Cone GenusImpl

private theorem sStrictBound (n : ℕ) : n < ex n := by
  have : n + 2 ≤ (n + 2) ^ (n + 2) := Nat.le_self_pow (by omega) _
  unfold ex; omega

private theorem monotoneInProof_8 : Monotone ex := fun a b h => by
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem powBoundInProof_121 (n : ℕ) : (n + 2) ^ 2 ≤ ex n := Nat.pow_le_pow_right (by omega) (by omega)

private theorem powBoundInProof_900 {n : ℕ} (hn : 2 ≤ n) : (n + 2) ^ 4 ≤ ex n :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem monotoneGtPow_4 (g : ℕ) : Monotone fun k => ex^[k] g :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (sStrictBound _).le

private theorem yLeGenus (g k : ℕ) : k ≤ ex^[k] g := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [Function.iterate_succ_apply']; exact Nat.succ_le_of_lt (ih.trans_lt (sStrictBound _))

private theorem genusBound_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (k b : ℕ) : ex^[k] b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (monotoneInProof_8 ih).trans (hG.2 _)

private theorem monotoneGtPow_5 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (sStrictBound _).le.trans (hG.2 _)

private theorem monotoneInProof_87 : Monotone powLeAck_2 := fun a b h => by
  unfold powLeAck_2
  calc ex^[ex^[9] a] a ≤ ex^[ex^[9] a] b := monotoneInProof_8.iterate _ h
    _ ≤ ex^[ex^[9] b] b := monotoneGtPow_4 b (monotoneInProof_8.iterate 9 h)

private theorem addBound_566 {G G' : ℕ → ℕ} (h : ClosedConditionDimCondition 1 G G') (g n : ℕ) : ex (arithmeticGeneratorsCondition g n) ≤ G' (g + n) := by
  set b := g + n
  have h10Impl : ex^[9] b + 4 ≤ ex^[10] b := by
    rw [show ex^[10] b = ex (ex^[9] b) from Function.iterate_succ_apply' ex 9 b]
    have := powBoundInProof_121 (ex^[9] b)
    nlinarith
  have hT : ex^[9] b + 4 ≤ G^[99] b :=
    h10Impl.trans ((monotoneGtPow_4 b (by norm_num : 10 ≤ 99)).trans (genusBound_3 h.1 99 b))
  calc ex (arithmeticGeneratorsCondition g n) = ex^[4 + ex^[9] b] b := by
        rw [Function.iterate_add_apply]; rfl
    _ = ex^[ex^[9] b + 4] b := by rw [Nat.add_comm]
    _ ≤ G^[ex^[9] b + 4] b := genusBound_3 h.1 _ _
    _ ≤ G^[G^[99] b] b := monotoneGtPow_5 h.1 b hT
    _ ≤ G' b := h.2 b

private theorem cardBound_18 (g r : ℕ) (S₀ : Finset ℕ) (hCardIdentity_4 : CardCondition_8 g S₀) (hr : r ≤ 2 ^ (2 * g)) :
    2 * (GenusImpl.rangeIccInProof g).card + (2 * g + 3) + r + powLeAck_2 g + small g + small g * (1 + ∑ i ∈ S₀, i) ≤
      ex (powLeAck_2 g) := by
  have hpowImpl : ∀ n, n ^ n ≤ ex n := fun n =>
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have ha : 4 * g + 4 ≤ ex g := by have := powBoundInProof_121 g; nlinarith
  have h12 : ex g ≤ ex (ex g) := (sStrictBound _).le
  have h23 : ex (ex g) ≤ ex (ex (ex g)) := (sStrictBound _).le
  have ltTransPolynomialIdentityLt : ex (ex (ex g)) ≤ ex (ex (ex (ex g))) := (sStrictBound _).le
  have h4 : ex (ex (ex (ex g))) ≤ powLeAck_2 g :=
    monotoneGtPow_4 g ((by norm_num : 4 ≤ 9).trans (yLeGenus g 9))
  have hcard : (GenusImpl.rangeIccInProof g).card = (4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1) := by
    have h1 : ((4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ))).toNat = (4 * g + 2) ^ 2 + 2 * g + 1 := by
      have : (4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ)) = (((4 * g + 2) ^ 2 + 2 * g + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [GenusImpl.rangeIccInProof, Finset.card_product, Finset.card_range, Int.card_Icc, h1]
  have hN : 2 * (GenusImpl.rangeIccInProof g).card ≤ ex (ex g) := by
    rw [hcard]
    have h5 := powBoundInProof_900 (n := ex g) (by omega)
    have hb : 4 * g + 2 ≤ ex g := by omega
    have hc : 2 * g + 1 ≤ ex g := by omega
    have hb2 : (4 * g + 2) ^ 2 ≤ ex g ^ 2 := Nat.pow_le_pow_left hb 2
    calc 2 * ((4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1)) ≤ 2 * (ex g * (ex g ^ 2 + ex g)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul hb (by omega))
      _ ≤ (ex g + 2) ^ 4 := by nlinarith [Nat.zero_le (ex g ^ 4), Nat.zero_le (ex g ^ 3)]
      _ ≤ ex (ex g) := h5
  have hR : r ≤ ex (ex g) := by
    have e1 : 2 ^ (2 * g) ≤ (2 * g + 2) ^ (2 * g) := Nat.pow_le_pow_left (by omega) _
    have e2 : (2 * g + 2) ^ (2 * g) ≤ (2 * g + 2) ^ (2 * g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have e3Impl : ex (2 * g) ≤ ex (ex g) := monotoneInProof_8 (by omega)
    have e4 : ex (2 * g) = (2 * g + 2) ^ (2 * g + 2) := rfl
    omega
  have hW : small g ≤ ex (ex (ex g)) := by
    have h5 : (4 * g + 2) ^ 4 ≤ ex (ex g) :=
      (Nat.pow_le_pow_left (by omega) 4).trans (powBoundInProof_900 (n := ex g) (by omega))
    calc small g ≤ ((4 * g + 2) ^ 4) ^ ((4 * g + 2) ^ 4) := Nat.factorial_le_pow _
      _ ≤ ex ((4 * g + 2) ^ 4) := hpowImpl _
      _ ≤ ex (ex (ex g)) := monotoneInProof_8 h5
  have hE : small g * (1 + ∑ i ∈ S₀, i) ≤ ex (ex (ex (ex g))) := by
    have hs : ∑ i ∈ S₀, i ≤ S₀.card * (2 * g) := by
      simpa using Finset.sum_le_card_nsmul S₀ id (2 * g) fun i hi => (hCardIdentity_4.2 i hi).2.le
    rw [hCardIdentity_4.1] at hs
    have h1 : 1 + ∑ i ∈ S₀, i ≤ ex (ex (ex g)) := by
      have := powBoundInProof_121 (ex g)
      have : (4 * g + 4 + 2) ^ 2 ≤ (ex g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    calc small g * (1 + ∑ i ∈ S₀, i) ≤ ex (ex (ex g)) * ex (ex (ex g)) := Nat.mul_le_mul hW h1
      _ ≤ (ex (ex (ex g)) + 2) ^ 2 := by nlinarith
      _ ≤ ex (ex (ex (ex g))) := powBoundInProof_121 _
  have h6Impl : 6 * powLeAck_2 g ≤ ex (powLeAck_2 g) := by have := powBoundInProof_121 (powLeAck_2 g); nlinarith
  omega

private theorem rangeIccEqGenus (g n : ℕ) :
    (rangeIccInProof g n).card = (GenusImpl.rangeIccInProof g).card + n * (4 * g + 1) := by
  simp [rangeIccInProof, Finset.card_disjSum, Finset.card_product]

private theorem cardLePow {G G' : ℕ → ℕ} (h : ClosedConditionDimCondition 1 G G') (g n r : ℕ) (S₀ : Finset ℕ) (hg : 0 < g)
    (hCardIdentity_4 : CardCondition_8 g S₀) (hr : r ≤ 2 ^ (2 * g)) :
    2 * (rangeIccInProof g n).card + (2 * g + 3) + r + arithmeticGeneratorsCondition g n + small g + small g * (1 + ∑ i ∈ S₀, i) ≤ G' (g + n) := by
  rw [rangeIccEqGenus]
  have h₁ := cardBound_18 g r S₀ hCardIdentity_4 hr
  have h₂ : ex (powLeAck_2 g) ≤ ex (powLeAck_2 (g + n)) := monotoneInProof_8 (monotoneInProof_87 (by omega))
  have h₃ : 2 * (n * (4 * g + 1)) ≤ ex (powLeAck_2 (g + n)) := by
    obtain ⟨b, hDualNumber⟩ : ∃ b, b = g + n := ⟨_, rfl⟩
    rw [← hDualNumber]
    have hb : (b + 2) ^ 3 ≤ ex b := Nat.pow_le_pow_right (by omega) (by omega)
    have hb' : ex b ≤ powLeAck_2 b := monotoneGtPow_4 b ((by norm_num : 1 ≤ 9).trans (yLeGenus b 9))
    have hn : n ≤ b := by omega
    have hg' : g ≤ b := by omega
    have toIntegerInProof : 2 * (b * (4 * b + 1)) ≤ (b + 2) ^ 3 := by
      rcases Nat.lt_or_ge b 2 with h2 | h2
      · have hb1 : b = 1 := by omega
        subst hb1
        norm_num
      · nlinarith [Nat.mul_le_mul_right (b * b) h2]
    have : 2 * (n * (4 * g + 1)) ≤ (b + 2) ^ 3 := by
      calc 2 * (n * (4 * g + 1)) ≤ 2 * (b * (4 * b + 1)) := by gcongr
        _ ≤ (b + 2) ^ 3 := toIntegerInProof
    exact this.trans (hb.trans (hb'.trans (sStrictBound _).le))
  have h₄ : ex (powLeAck_2 (g + n)) ≤ arithmeticGeneratorsCondition g n := by
    show ex (powLeAck_2 (g + n)) ≤ ex (ex (ex (powLeAck_2 (g + n))))
    exact (sStrictBound _).le.trans (sStrictBound _).le
  have h₅ : 3 * arithmeticGeneratorsCondition g n ≤ ex (arithmeticGeneratorsCondition g n) := by have := powBoundInProof_121 (arithmeticGeneratorsCondition g n); nlinarith
  have h₆ := addBound_566 h g n
  omega

private theorem boundedDegree {σ : Type} {s t : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded s p) (hst : s ≤ t) :
    Bounded t p :=
  ⟨h.1.trans hst, h.2.trans (Nat.pow_le_pow_right (by norm_num) hst)⟩

private theorem ringHomEqM {R : Type} [CommRing R] {g n : ℕ} (M : CellData R g n) :
    M.map (RingHom.id R) = M := by
  obtain ⟨⟨cardLeDistBound, f⟩, val⟩ := M
  simp only [CellData.map, MvPolynomialPolynomialConstBallData.map, RingHom.coe_id, Function.id_comp, CellData.mk.injEq, MvPolynomialPolynomialConstBallData.mk.injEq, true_and,
    and_true]
  funext j
  ext l
  simp

private theorem aevalEqAlgebraMap_20 {L σ : Type} [Field L] [Fintype σ] (x y : σ → L) (p : MvPolynomial σ ℤ) :
    aeval (fun k => algebraMap L (DualNumber L) (x k) + DualNumber.eps * algebraMap L (DualNumber L) (y k)) p =
      algebraMap L (DualNumber L) (aeval x p) +
        DualNumber.eps * algebraMap L (DualNumber L) (∑ k, y k * aeval x (pderiv k p)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    have hX : ∑ k, y k * aeval x (pderiv k (X i : MvPolynomial σ ℤ)) = y i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [pderiv_X_of_ne (Ne.symm hk)]
      · simp
    have hs : ∑ k, y k * aeval x (pderiv k (p * X i)) =
        aeval x p * y i + x i * ∑ k, y k * aeval x (pderiv k p) := by
      rw [← hX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [map_mul, map_mul, aeval_X, aeval_X, hp, hs]
    simp only [map_add, map_mul]
    linear_combination (algebraMap L (DualNumber L) (∑ k, y k * aeval x (pderiv k p)) *
      algebraMap L (DualNumber L) (y i)) * DualNumber.eps_mul_eps (R := L)

private theorem cIdentity_28 {L : Type} [Field L] {a a' c c' : L}
    (h : algebraMap L (DualNumber L) a + DualNumber.eps * algebraMap L (DualNumber L) c =
      algebraMap L (DualNumber L) a' + DualNumber.eps * algebraMap L (DualNumber L) c') : c = c' := by
  have := congrArg TrivSqZeroExt.snd h
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using this

variable {g n N q : ℕ} {S₀ S : Finset ℕ} {co : Fin N → CardCarrier n}
  {P : Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ}

private def CharZeroIsFormCondition (g n : ℕ) (S₀ S : Finset ℕ) (co : Fin N → CardCarrier n)
    (P : Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ) : Prop :=
  ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (M : CellData L g n), M.IsFormImpl S₀ →
    ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
      ((∃ D, (M.map ρ).SmoothMatrixMembershipCondition S b D ∧ D.evalIdentity_2 ∘ co = z) ↔
        ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ M.evalIdentity_2 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
      {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ M.evalIdentity_2 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

private theorem aevalIff_47 (hP : CharZeroIsFormCondition g n S₀ S co P) {L : Type} [Field L] [CharZero L]
    (M : CellData L g n) (hM : M.IsFormImpl S₀) (z : Fin N → L) :
    (∃ w : Fin (2 * g + 3) → L, ∀ i, aeval (Sum.elim (M.evalIdentity_2 ∘ co) (Sum.elim z w)) (P i) = 0) ↔
      ∃ b D, M.SmoothMatrixMembershipCondition S b D ∧ D.evalIdentity_2 ∘ co = z := by
  have hidImpl : ∀ b : Fin (2 * g) → L, (∃ D, M.SmoothMatrixMembershipCondition S b D ∧ D.evalIdentity_2 ∘ co = z) ↔
      ∃ u : Fin 3 → L, ∀ i, aeval (Sum.elim (M.evalIdentity_2 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0 := fun b => by
    simpa only [ringHomEqM, RingHom.coe_id, Function.id_comp] using (hP L L (RingHom.id L) M hM z b).1
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun h => w (Fin.castAdd 3 h), (hidImpl _).2 ⟨fun j => w (Fin.natAdd (2 * g) j), ?_⟩⟩
    rwa [Fin.append_castAdd_natAdd]
  · rintro ⟨b, hb⟩
    obtain ⟨u, hu⟩ := (hidImpl b).1 hb
    exact ⟨Fin.append b u, hu⟩

private theorem vEqZero_23 (hg : 0 < g) (hSLImpl : GenusImpl.IsUnitSmallCondition) (dualNumber_36 : GenusImpl.CoeffFrameCondition) (hML : IsAdmissibleSubsemiringDepCondition)
    (hP : CharZeroIsFormCondition g n S₀ S co P) {L : Type} [Field L] [CharZero L] (M : CellData L g n) (hM : M.IsFormImpl S₀)
    (w : Fin N ⊕ Fin (2 * g + 3) → L) (hw : ∀ i, aeval (Sum.elim (M.evalIdentity_2 ∘ co) w) (P i) = 0)
    (v : Fin N ⊕ Fin (2 * g + 3) → L)
    (hvImpl : ∀ i, ∑ l, v l * aeval (Sum.elim (M.evalIdentity_2 ∘ co) w) (pderiv (Sum.inr l) (P i)) = 0) : v = 0 := by
  classical
  set ρ : L →+* DualNumber L := algebraMap L (DualNumber L) with hρ
  let z : (Fin N ⊕ Fin (2 * g + 3) → L) → Fin N → DualNumber L :=
    fun t p => ρ (w (Sum.inl p)) + DualNumber.eps * ρ (t (Sum.inl p))
  let u : (Fin N ⊕ Fin (2 * g + 3) → L) → Fin (2 * g + 3) → DualNumber L :=
    fun t j => ρ (w (Sum.inr j)) + DualNumber.eps * ρ (t (Sum.inr j))
  have heq : ∀ t : Fin N ⊕ Fin (2 * g + 3) → L,
      (∀ i, ∑ l, t l * aeval (Sum.elim (M.evalIdentity_2 ∘ co) w) (pderiv (Sum.inr l) (P i)) = 0) →
      ∀ i, aeval (Sum.elim (ρ ∘ M.evalIdentity_2 ∘ co) (Sum.elim (z t) (u t))) (P i) = 0 := by
    intro t ht i
    have h := aevalEqAlgebraMap_20 (Sum.elim (M.evalIdentity_2 ∘ co) w) (Sum.elim 0 t) (P i)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ht i, hw i,
      map_zero, mul_zero, add_zero] at h
    have hptImpl : Sum.elim (ρ ∘ M.evalIdentity_2 ∘ co) (Sum.elim (z t) (u t)) = fun k =>
        algebraMap L (DualNumber L) (Sum.elim (M.evalIdentity_2 ∘ co) w k) +
          DualNumber.eps * algebraMap L (DualNumber L) (Sum.elim 0 t k) := by
      funext k
      rcases k with p | p | j <;> simp [z, u, ρ]
    rw [hptImpl]
    exact h
  have h₀ := heq 0 fun i => by simp
  have h₁ := heq v hvImpl
  have finsuppSingle_53 : IsUnit (small g : DualNumber L) := by
    have : (small g : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    simpa using this.isUnit.map ρ
  have hframesInProof := hML L g n M hg hM.2
  have hmapImpl : (M.map ρ).IsAdmissibleImpl := (hframesInProof.2.2.2.2.2.2 (DualNumber L) ρ).1
  have aevalElim_16 : ∀ t, (∀ i, aeval (Sum.elim (ρ ∘ M.evalIdentity_2 ∘ co) (Sum.elim (z t) (u t))) (P i) = 0) →
      ∃ D, (M.map ρ).SmoothMatrixMembershipCondition S (fun h => u t (Fin.castAdd 3 h)) D ∧ D.evalIdentity_2 ∘ co = z t := fun t ht =>
    (hP L _ ρ M hM (z t) _).1.2 ⟨fun j => u t (Fin.natAdd (2 * g) j), by rwa [Fin.append_castAdd_natAdd]⟩
  obtain ⟨D₀, hFactorialIdentity, hz₀⟩ := aevalElim_16 0 h₀
  obtain ⟨D₁, hPowBound_73, hz₁⟩ := aevalElim_16 v h₁
  have hI : (Ideal.span {DualNumber.eps} : Ideal (DualNumber L)) ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot]
  have hb : (fun h => u v (Fin.castAdd 3 h)) = fun h => u 0 (Fin.castAdd 3 h) :=
    dualNumber_36 (DualNumber L) g (M.map ρ).toMvPolynomialPolynomialConstBallData D₁.toMvPolynomialPolynomialConstBallData D₀.toMvPolynomialPolynomialConstBallData S _ _ _ hg finsuppSingle_53 hmapImpl.1 hI
      (fun h => Ideal.mem_span_singleton.2 (Dvd.intro (ρ (v (Sum.inr (Fin.castAdd 3 h))))
        (by simp only [u, Pi.zero_apply, map_zero, mul_zero, add_zero]; ring)))
      hPowBound_73.1 hFactorialIdentity.1
  have hPolynomialMembership : D₁.toMvPolynomialPolynomialConstBallData = D₀.toMvPolynomialPolynomialConstBallData :=
    ((hSLImpl (DualNumber L) g (M.map ρ).toMvPolynomialPolynomialConstBallData hg finsuppSingle_53 hmapImpl.1).1 S _ D₀.toMvPolynomialPolynomialConstBallData hFactorialIdentity.1.1).2.1 D₁.toMvPolynomialPolynomialConstBallData
      (hb ▸ hPowBound_73.1.1)
  have hvalImpl : D₁.val = D₀.val := by
    have hEraseIdxEqMemOfMemTake : (M.map ρ).SmoothMatrixMembershipCondition S (fun h => u 0 (Fin.castAdd 3 h)) ⟨D₀.toMvPolynomialPolynomialConstBallData, D₁.val⟩ := by
      rw [← hPolynomialMembership, ← hb]; exact hPowBound_73
    exact ((hML (DualNumber L) g n (M.map ρ) hg hmapImpl).2.2.2.2.2.1 finsuppSingle_53 S _ D₀.toMvPolynomialPolynomialConstBallData hFactorialIdentity.1).unique hEraseIdxEqMemOfMemTake hFactorialIdentity
  have hD : D₁ = D₀ := by
    obtain ⟨C₁, v₁⟩ := D₁
    obtain ⟨C₀, v₀⟩ := D₀
    simp only at hPolynomialMembership hvalImpl
    rw [hPolynomialMembership, hvalImpl]
  have hz : z v = z 0 := by rw [← hz₁, ← hz₀, hD]
  have hw' : Fin.append (fun h => u 0 (Fin.castAdd 3 h)) (fun j => u v (Fin.natAdd (2 * g) j)) = u v := by
    rw [← hb, Fin.append_castAdd_natAdd]
  have hu : (fun j => u v (Fin.natAdd (2 * g) j)) = fun j => u 0 (Fin.natAdd (2 * g) j) :=
    (hP L _ ρ M hM (z 0) (fun h => u 0 (Fin.castAdd 3 h))).2
      (show ∀ i, _ by rw [hw', ← hz]; exact h₁) (show ∀ i, _ by rw [Fin.append_castAdd_natAdd]; exact h₀)
  funext k
  rcases k with p | j
  · exact cIdentity_28 (congrFun hz p)
  · induction j using Fin.addCases with
    | left h => exact cIdentity_28 (congrFun hb h)
    | right j => exact cIdentity_28 (congrFun hu j)

attribute [local irreducible] powLeAck_2 small arithmeticGeneratorsCondition

theorem rangeIccCard : ArithmeticFixedDegreeCondition_2 := by
  intro germInProof_19 hML hEvalGtElim hDi isLocalRingResidue_5 G G' hJImpl g n S₀ hg hCardIdentity_4
  classical
  let co : Fin (rangeIccInProof g n).card → CardCarrier n := fun p => ((rangeIccInProof g n).equivFin.symm p).1
  have hinj : Function.Injective co := fun p p' h => (rangeIccInProof g n).equivFin.symm.injective (Subtype.ext h)
  have hrange : Set.range co = rangeIccInProof g n := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩; exact ((rangeIccInProof g n).equivFin.symm p).2
    · intro hx; exact ⟨(rangeIccInProof g n).equivFin ⟨x, hx⟩, by simp [co]⟩
  let cells : Finset (Finset ℕ) := (Finset.range (2 * g)).powerset.filter (CardCondition_8 g)
  have hmem : ∀ S, S ∈ cells ↔ CardCondition_8 g S := fun S => by
    simp only [cells, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
    exact fun h i hi => Finset.mem_range.2 (h.2 i hi).2
  let cell : Fin cells.card → Finset ℕ := fun i => (cells.equivFin.symm i).1
  have hcell : ∀ i, CardCondition_8 g (cell i) := fun i => (hmem _).1 (cells.equivFin.symm i).2
  let base : Fin cells.card := cells.equivFin ⟨S₀, (hmem S₀).2 hCardIdentity_4⟩
  have hbase : cell base = S₀ := by simp [cell, base]
  have hInjectiveEqCells : Function.Injective cell := fun i i' h => cells.equivFin.symm.injective (Subtype.ext h)
  have hRangeEqCardCondition : Set.range cell = {S | CardCondition_8 g S} := by
    ext S
    constructor
    · rintro ⟨i, rfl⟩; exact hcell i
    · intro hS; exact ⟨cells.equivFin ⟨S, (hmem S).2 hS⟩, by simp [cell]⟩
  have hr : cells.card ≤ 2 ^ (2 * g) := by
    simpa using Finset.card_filter_le (Finset.range (2 * g)).powerset (CardCondition_8 g)
  obtain ⟨E, hEb, hE⟩ := hEvalGtElim g n _ S₀ co hg hCardIdentity_4 hinj hrange
  choose δ hLeTransIdentity_47 hδ using fun i => hDi g n _ (cell i) co hg (hcell i) hinj hrange
  choose P hPb hP using fun i => isLocalRingResidue_5 g n _ S₀ co hg hCardIdentity_4 hinj hrange (cell i) (hcell i)
  let Q : System := ⟨(rangeIccInProof g n).card, 2 * g + 3, cells.card, arithmeticGeneratorsCondition g n, fun p => (co p).expBound, small g,
    small g * (1 + ∑ i ∈ S₀, i), Finset.univ.filter fun p => co p ∈ icc_3 g n, base, E, P, δ⟩
  have hsize := cardLePow hJImpl g n cells.card S₀ hg hCardIdentity_4 hr
  have hHvalid_2 : arithmeticGeneratorsCondition g n ≤ G' (g + n) := by omega
  refine ⟨Q, co, cell, ⟨⟨hrange, fun p => rfl, fun p => by simp [Q]⟩, ⟨rfl, rfl⟩, ⟨hbase, hInjectiveEqCells, hRangeEqCardCondition⟩,
    hE, fun L _ _ M hM z => aevalIff_47 (hP z.1) M hM z.2,
    fun L _ _ M S b hM hb v hvImpl =>
      vEqZero_23 hg germInProof_19.cells.extensionsInProof_2 germInProof_19.cells.normLePadicAlgCl hML (hP S) M hM b hb v hvImpl,
    fun R _ D S => hδ S R D⟩, ?_, fun i => ⟨boundedDegree (hEb i) hHvalid_2, fun S =>
      ⟨boundedDegree (hPb S i) hHvalid_2, boundedDegree (hLeTransIdentity_47 S i) hHvalid_2⟩⟩⟩
  show 2 * (rangeIccInProof g n).card + (2 * g + 3) + cells.card + arithmeticGeneratorsCondition g n + small g + small g * (1 + ∑ i ∈ S₀, i) ≤
    G' (g + n)
  exact hsize

end Arithmetic.MilnorWood.MarkedCurves.ProofTable
