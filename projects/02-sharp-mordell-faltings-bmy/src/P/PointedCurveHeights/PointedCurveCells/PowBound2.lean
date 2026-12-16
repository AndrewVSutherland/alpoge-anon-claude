import P.PointedCurveHeights.PointedCurveCells.PowBound3

noncomputable section

open MvPolynomial Arithmetic.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.LogCondition_10
open LeInductionIterateTheory

variable {R : Type} [CommRing R] {g : ℕ}

private theorem kBound_20 (ν : RingSeminorm R) (hν : ν 1 ≤ 1) (k : ℕ) : ν (k : R) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    calc ν ((k : R) + 1) ≤ ν (k : R) + ν 1 := map_add_le_add ν _ _
      _ ≤ k + 1 := by linarith

private theorem sLePow (s : ℕ) : s ≤ 2 ^ s := Nat.lt_two_pow_self.le

private theorem mulBoundInProof_322 {c x : ℕ} (hc : c ≤ x + 2) : c * x ≤ ex x := by
  unfold ex
  calc c * x ≤ (x + 2) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hc (by omega)
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem powIdentity_424 (k m s : ℕ) : ex^[k] (ex^[m] s) = ex^[m + k] s := by
  rw [← Function.iterate_add_apply, Nat.add_comm]

private theorem sumEqDegree (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private theorem mvPolynomialLeK_2 (i : Fin 2) (k : ℕ) : (X i ^ k : MvPolynomial (Fin 2) R).totalDegree ≤ k := by
  rw [X_pow_eq_monomial]
  exact (totalDegree_monomial_le _ _).trans (by simp)

private theorem totalDegreeLeB_2 {a b : ℕ} (hab : a ≤ b) {F : MvPolynomial (Fin 2) R}
    (hF : SupportCondition a b F) : F.totalDegree ≤ b := by
  have hG : (F - X 1 ^ a + X 0 ^ b).totalDegree ≤ b := by
    unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun m hm => ?_
    have hw := hF m hm
    rw [sumEqDegree]
    by_contra hc
    have h1 : b * a ≤ (m 0 + m 1) * a := Nat.mul_le_mul_right a (not_le.mp hc).le
    have h2 : m 1 * a ≤ m 1 * b := Nat.mul_le_mul_left (m 1) hab
    nlinarith
  have hF' : F = (F - X 1 ^ a + X 0 ^ b) + X 1 ^ a - X 0 ^ b := by ring
  rw [hF']
  exact (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
    (max_le hG ((mvPolynomialLeK_2 1 a).trans hab))) (mvPolynomialLeK_2 0 b))

private theorem pderivEqZero (F : MvPolynomial (Fin 2) R) : (pderiv 1 F).totalDegree ≤ F.totalDegree := by
  conv_lhs => unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun m hm => ?_
  have hm' : m + Finsupp.single 1 1 ∈ F.support := by
    rw [mem_support_iff] at hm ⊢
    rw [coeff_pderiv] at hm
    intro h
    rw [h, zero_mul] at hm
    exact hm rfl
  have := le_totalDegree hm'
  rw [sumEqDegree] at this ⊢
  simp only [Finsupp.add_apply, Finsupp.single_apply] at this
  simp at this
  omega

private theorem pderivLePow (ν : RingSeminorm R) (hν : ν 1 ≤ 1) {F : MvPolynomial (Fin 2) R} {E : ℕ}
    (hdegImpl : F.totalDegree ≤ 2 ^ E) (hc : ∀ m, ν (F.coeff m) ≤ 2 ^ E) (m : Fin 2 →₀ ℕ) :
    ν ((pderiv 1 F).coeff m) ≤ 2 ^ (2 * E) := by
  rw [coeff_pderiv]
  by_cases h0 : F.coeff (m + Finsupp.single 1 1) = 0
  · rw [h0, zero_mul, map_zero]
    positivity
  · have hm' : m + Finsupp.single 1 1 ∈ F.support := mem_support_iff.2 h0
    have hdm := le_totalDegree hm'
    rw [sumEqDegree] at hdm
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hdm
    simp at hdm
    have hk : m 1 + 1 ≤ 2 ^ E := by omega
    have hn : ν ((m 1 : R) + 1) ≤ 2 ^ E := by
      have := kBound_20 ν hν (m 1 + 1)
      push_cast at this
      exact this.trans (by exact_mod_cast hk)
    calc ν (F.coeff (m + Finsupp.single 1 1) * ((m 1 : R) + 1))
        ≤ ν (F.coeff (m + Finsupp.single 1 1)) * ν ((m 1 : R) + 1) := map_mul_le_mul ν _ _
      _ ≤ 2 ^ E * 2 ^ E := mul_le_mul (hc _) hn (by positivity) (by positivity)
      _ = 2 ^ (2 * E) := by rw [← pow_add, two_mul]

private theorem xLePow (bGt : SmoothHypersurfacesEffectiveForm) {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {s s' : ℕ} {y : R⸨X⸩} (h : Bd ν s y)
    (hs : s ≤ s') : Bd ν s' y :=
  ((bGt R ν hν).2.1 s y h).1 s' hs

private theorem powBoundInProof_75 (bGt : SmoothHypersurfacesEffectiveForm) {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {s : ℕ} (hs : 1 ≤ s) {y z : R⸨X⸩}
    (hy : Bd ν s y) (hz : Bd ν s z) : Bd ν (2 * s) (y + z) := by
  have h := (bGt R ν hν).2.2.1 (Fin 2) Finset.univ ![y, z] s
    (by simpa using (Nat.pow_le_pow_right (by norm_num) hs : 2 ^ 1 ≤ 2 ^ s))
    (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using h

private theorem mulGt_112 (bGt : SmoothHypersurfacesEffectiveForm) {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {C : MvPolynomialPolynomialConstBallData R g} {a s : ℕ} (hs : 1 ≤ s)
    (hasImpl : a ≤ s) (b : Fin a → ℕ) (hb : ∀ h, b h ≤ s) (hf : ∀ j ≤ a, Bd ν s (C.f j)) :
    Bd ν (8 * s) (C.instMulIdentityCard fun h => (b h : R)) := by
  have htermImpl : ∀ h ∈ (Finset.univ : Finset (Fin a)), Bd ν (2 * s) ((b h : R) • C.f h) := by
    intro h _
    refine ((bGt R ν hν).2.1 s _ (hf h h.2.le)).2.2.2.1 _ ?_
    exact (kBound_20 ν hν _).trans (by exact_mod_cast (hb h).trans (sLePow s))
  have hsum := (bGt R ν hν).2.2.1 (Fin a) Finset.univ (fun h => (b h : R) • C.f h) (2 * s)
    (by simp; exact hasImpl.trans ((sLePow s).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))) htermImpl
  have h := powBoundInProof_75 bGt hν (by omega) (xLePow bGt hν (hf a le_rfl) (by omega : s ≤ 2 * (2 * s))) hsum
  exact xLePow bGt hν h (by omega)

private theorem aevalPderiv_3 (bGt : SmoothHypersurfacesEffectiveForm) {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {s : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (hdegImpl : F.totalDegree ≤ s) (hc : ∀ m, ν (F.coeff m) ≤ 2 ^ ex^[3] s)
    (hy : Bd ν s y) (hz : Bd ν s z) : Bd ν (ex^[6] s) (aeval ![y, z] (pderiv 1 F)) := by
  have h3 : s ≤ ex^[3] s := powBoundInProof_6 (Nat.zero_le 3) s
  have h4 : 2 * ex^[3] s ≤ ex^[4] s := by
    rw [show ex^[4] s = ex (ex^[3] s) from Function.iterate_succ_apply' ex 3 s]
    exact mulBoundInProof_322 (by omega)
  have hd : (pderiv 1 F).totalDegree ≤ ex^[4] s :=
    (pderivEqZero F).trans (hdegImpl.trans (h3.trans (powBoundInProof_6 (by norm_num) s)))
  have hcd : ∀ m, ν ((pderiv 1 F).coeff m) ≤ 2 ^ ex^[4] s := fun m =>
    (pderivLePow ν hν (hdegImpl.trans (h3.trans (sLePow _))) hc m).trans
      (pow_le_pow_right₀ (by norm_num) h4)
  have hSBound_4 : s ≤ ex^[4] s := powBoundInProof_6 (Nat.zero_le 4) s
  have := (bGt R ν hν).2.2.2.1 (ex^[4] s) y z (pderiv 1 F) (xLePow bGt hν hy hSBound_4) (xLePow bGt hν hz hSBound_4) hd hcd
  have e : ex (ex (ex^[4] s)) = ex^[6] s := by rw [← powIdentity_424 2 4 s]; rfl
  rwa [e] at this

theorem powBoundInProof_841 (atTopInProof_3 : ArithmeticFixedDegreeCarrier_3) (searchInProof_2 : SmoothHypersurfacesEffectiveForm) {C : MvPolynomialPolynomialConstBallData R g} (hg : 0 < g) {t : R}
    {b : Fin (4 * g + 2) → ℕ} {b' : Fin (4 * g + 3) → ℕ} {d : R} (hd : C.MvPolynomialAevalCondition_29 t b b' d)
    (h₁ : CoeffCondition_2 (2 * g) (C.f (2 * g))) (h₂ : CoeffCondition_2 (2 * g + 1) (C.f (2 * g + 1)))
    (h₃ : CoeffCondition_2 (4 * g + 2) (C.instMulIdentityCard fun h => (b h : R))) (h₄ : CoeffCondition_2 (4 * g + 3) (C.instMulIdentityCard fun h => (b' h : R)))
    (h₅ : ∀ F₁, SupportConditionAevalCondition (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁ →
      CoeffCondition_2 (4 * g ^ 2 - 1) (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)))
    (h₆ : ∀ F₂, SupportConditionAevalCondition (4 * g + 2) (4 * g + 3) (C.instMulIdentityCard fun h => (b h : R)) (C.instMulIdentityCard fun h => (b' h : R)) F₂ →
      ∀ y : R⸨X⸩, CoeffCondition_2 (4 * g ^ 2 - 1) y →
      CoeffCondition_2 (13 * (4 * g ^ 2 - 1) + 1) (aeval ![C.instMulIdentityCard fun h => (b h : R), C.instMulIdentityCard fun h => (b' h : R)] (pderiv 1 F₂) +
        y * C.f (12 * (4 * g ^ 2 - 1) + 1)))
    (ν : RingSeminorm R) (hν : ν 1 ≤ 1) (n : ℕ) (hn : 10000 * g ^ 4 ≤ ex^[n] g)
    (hf : ∀ j ≤ 12 * (4 * g ^ 2 - 1) + 1, Bd ν (ex^[n] g) (C.f j)) (ht : ν t ≤ 2 ^ ex^[n] g)
    (hb : ∀ h, b h ≤ ex^[n] g) (hb' : ∀ h, b' h ≤ ex^[n] g) :
    ν d ≤ 2 ^ ex^[n + 40] g := by
  obtain ⟨F₁, F₂, F₃, y, hF₁, hF₂, rfl, arithmeticCondition_168, rfl⟩ := hd
  set s₀ := ex^[n] g with hs₀
  set s₁ := ex s₀ with hs₁
  have hg2 : g ≤ g ^ 2 := Nat.le_self_pow (by norm_num) g
  have hPowEqPowLePowRight_139 : g ^ 2 ≤ g ^ 4 := Nat.pow_le_pow_right hg (by norm_num)
  have hRingSeminorm : 10000 ≤ s₀ := by omega
  have h01Impl : s₀ ≤ s₁ := powBoundInProof_6 (Nat.zero_le 1) s₀
  have h8Impl : 8 * s₀ ≤ s₁ := mulBoundInProof_322 (by omega)
  have hM : 4 * g + 3 ≤ 12 * (4 * g ^ 2 - 1) + 1 := by omega
  have hf₁ : ∀ j ≤ 12 * (4 * g ^ 2 - 1) + 1, Bd ν s₁ (C.f j) := fun j hj => xLePow searchInProof_2 hν (hf j hj) h01Impl
  have hfb : Bd ν s₁ (C.instMulIdentityCard fun h => (b h : R)) :=
    xLePow searchInProof_2 hν (mulGt_112 searchInProof_2 hν (by omega) (by omega) b hb (fun j hj => hf j (by omega))) h8Impl
  have hTranscendentalDistinct : Bd ν s₁ (C.instMulIdentityCard fun h => (b' h : R)) :=
    xLePow searchInProof_2 hν (mulGt_112 searchInProof_2 hν (by omega) (by omega) b' hb' (fun j hj => hf j (by omega))) h8Impl
  have hCoprimeEqCoprimeSelfAddRight_2 : (2 * g).Coprime (2 * g + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
  have hab₁ : 2 * g * (2 * g + 1) ≤ s₁ := by
    have : 2 * g * (2 * g + 1) = 4 * g ^ 2 + 2 * g := by ring
    omega
  have hPowIdentity_215 : Bd ν s₁ (C.f (2 * g)) := hf₁ (2 * g) (by omega)
  have hAddIdentity_192 : Bd ν s₁ (C.f (2 * g + 1)) := hf₁ (2 * g + 1) (by omega)
  have hc₁ := ((atTopInProof_3 R (2 * g) (2 * g + 1) _ _ (by omega) (by omega) hCoprimeEqCoprimeSelfAddRight_2 h₁ h₂).2 F₁ hF₁).2.2 ν s₁ hν
    hPowIdentity_215 hAddIdentity_192 hab₁
  have hy₀ := aevalPderiv_3 searchInProof_2 hν ((totalDegreeLeB_2 (by omega) hF₁.1).trans (by omega)) hc₁
    hPowIdentity_215 hAddIdentity_192
  have hPowEqPowBound_15 : s₀ ≤ ex^[6] s₁ := h01Impl.trans (powBoundInProof_6 (Nat.zero_le 6) s₁)
  have hLe_77 : 2 * ex^[6] s₁ ≤ ex^[7] s₁ := by
    rw [show ex^[7] s₁ = ex (ex^[6] s₁) from Function.iterate_succ_apply' ex 6 s₁]
    exact mulBoundInProof_322 (by omega)
  have hy : Bd ν (ex^[7] s₁) (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)) :=
    xLePow searchInProof_2 hν (((searchInProof_2 R ν hν).2.1 _ _ hy₀).2.2.2.1 t
      (ht.trans (pow_le_pow_right₀ (by norm_num) hPowEqPowBound_15))) hLe_77
  have hCoprimeEqCoprimeSelfAddRight : (4 * g + 2).Coprime (4 * g + 3) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
  have hab₂ : (4 * g + 2) * (4 * g + 3) ≤ s₁ := by
    have : (4 * g + 2) * (4 * g + 3) = 16 * g ^ 2 + 20 * g + 6 := by ring
    omega
  have hc₂ := ((atTopInProof_3 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) hCoprimeEqCoprimeSelfAddRight h₃ h₄).2 F₂ hF₂).2.2 ν s₁ hν
    hfb hTranscendentalDistinct hab₂
  have hw₀ := aevalPderiv_3 searchInProof_2 hν ((totalDegreeLeB_2 (by omega) hF₂.1).trans (by omega)) hc₂ hfb hTranscendentalDistinct
  have hPowEqPowBound_24 : ex^[6] s₁ ≤ ex^[7] s₁ := powBoundInProof_6 (by norm_num) s₁
  have depInProof_132 : s₁ ≤ ex^[7] s₁ := powBoundInProof_6 (Nat.zero_le 7) s₁
  have hDivPosIdentity_4 : 2 * ex^[7] s₁ + 1 ≤ ex^[8] s₁ := by
    rw [show ex^[8] s₁ = ex (ex^[7] s₁) from Function.iterate_succ_apply' ex 7 s₁]
    have := mulBoundInProof_322 (c := 3) (x := ex^[7] s₁) (by omega)
    omega
  have hprodImpl := ((searchInProof_2 R ν hν).2.1 _ _ hy).2.2.2.2.1 _ (xLePow searchInProof_2 hν (hf₁ _ le_rfl) depInProof_132)
  have hw : Bd ν (2 * ex^[8] s₁) (aeval ![C.instMulIdentityCard fun h => (b h : R), C.instMulIdentityCard fun h => (b' h : R)] (pderiv 1 F₂) +
      t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁) * C.f (12 * (4 * g ^ 2 - 1) + 1)) :=
    powBoundInProof_75 searchInProof_2 hν (by omega) (xLePow searchInProof_2 hν hw₀ (hPowEqPowBound_24.trans (by omega))) (xLePow searchInProof_2 hν hprodImpl hDivPosIdentity_4)
  have hPowIdentity_25 : 2 * ex^[8] s₁ ≤ ex^[9] s₁ := by
    rw [show ex^[9] s₁ = ex (ex^[8] s₁) from Function.iterate_succ_apply' ex 8 s₁]
    exact mulBoundInProof_322 (by omega)
  set A := 4 * g ^ 2 - 1 with hA
  have hA0Impl : 0 < A := by omega
  have hCoprimeEqCoprimeMulRightAddRight : A.Coprime (13 * A + 1) := (Nat.coprime_mul_right_add_right A 1 13).2 (Nat.coprime_one_right _)
  have hymImpl := h₅ F₁ hF₁
  have hwmImpl := h₆ F₂ hF₂ _ hymImpl
  have memComplSingletonIff_6 : s₁ ≤ ex^[9] s₁ := powBoundInProof_6 (Nat.zero_le 9) s₁
  have hPowEqBy_243 : A * (13 * A + 1) ≤ ex^[9] s₁ := by
    have e1 : A * (13 * A + 1) ≤ 4 * g ^ 2 * (13 * (4 * g ^ 2) + 1) := Nat.mul_le_mul (by omega) (by omega)
    have e2 : 4 * g ^ 2 * (13 * (4 * g ^ 2) + 1) = 208 * g ^ 4 + 4 * g ^ 2 := by ring
    omega
  have hc₃ := ((atTopInProof_3 R A (13 * A + 1) _ _ hA0Impl (by omega) hCoprimeEqCoprimeMulRightAddRight hymImpl hwmImpl).2 F₃ arithmeticCondition_168).2.2 ν (ex^[9] s₁) hν
    (xLePow searchInProof_2 hν hy (powBoundInProof_6 (by norm_num) s₁)) (xLePow searchInProof_2 hν hw hPowIdentity_25) hPowEqBy_243 0
  refine hc₃.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [powIdentity_424, hs₁, show ex s₀ = ex^[1] s₀ from rfl, powIdentity_424, hs₀, powIdentity_424]
  exact powBoundInProof_6 (by omega) g

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.LogCondition_10
