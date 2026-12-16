import P.DiophantineApplications.PadicValuationGraphs.IsCurveFunctionField

noncomputable section

namespace Arithmetic.PadicValuationGraphs

open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField Module


namespace ackBoundThin

def MvPolynomialCardCondition_27 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] (z η : F)
    (a ρ : PadicAlgCl p) (w : Valuation F Γ) : Prop :=
  (∀ g, primrecSucc (w g) = 0) ∧ (∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖) ∧
  (∀ P : (PadicAlgCl p)[X], w (aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) P) =
    P.support.sup fun n => w (algebraMap _ F (P.coeff n))) ∧ w η < 1

def PlacePadicAlgClCondition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] (z η : F)
    (a : PadicAlgCl p) (u : Valuation F Γ) : Prop :=
  PlaceImpl (PadicAlgCl p) u ∧ primrecSucc (u (z - algebraMap _ F a)) = 1 ∧
    ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ u (η - algebraMap _ F t) < 1

theorem existsFlatVleft {p : ℕ} [Fact p.Prime] {c : PadicAlgCl p} (hc : ‖c‖ < 1) :
    ∃ ρ : PadicAlgCl p, IntegralIdentityLogCondition c 0 ρ := by
  by_cases h0 : c = 0
  · obtain ⟨ρ, h1, h2⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
    refine ⟨ρ, Or.inr rfl, norm_pos_iff.mp h1, h2, ?_⟩
    rw [h0, norm_zero]
    exact lt_max_of_lt_right h1
  · obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 2)
    have h1 : ‖ρ‖ ^ 2 = ‖c‖ := by rw [← norm_pow, hρ]
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr h0
    have kInProof : ρ ≠ 0 := by
      rintro rfl
      exact h0 (by rw [← hρ]; norm_num)
    have hDominantModulusEqLtOfLeOfNe : 0 < ‖ρ‖ := norm_pos_iff.mpr kInProof
    refine ⟨ρ, Or.inr rfl, kInProof, ?_, ?_⟩
    · nlinarith
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      nlinarith

namespace existsValuation_5

def absoluteValuePadicAlgCl (p : ℕ) [Fact p.Prime] : AbsoluteValue (PadicAlgCl p) ℝ where
  toFun := fun x => ‖x‖
  map_mul' := norm_mul
  nonneg' := norm_nonneg
  eq_zero' := fun _ => norm_eq_zero
  add_le' := norm_add_le

theorem normIdentity_92 (p : ℕ) [Fact p.Prime] (x : PadicAlgCl p) :
    absoluteValuePadicAlgCl p x = ‖x‖ :=
  rfl

theorem isNonarchimedeanInProof_8 (p : ℕ) [Fact p.Prime] :
    IsNonarchimedean (absoluteValuePadicAlgCl p) :=
  PadicAlgCl.isNonarchimedean p

theorem isNonarchimedeanEqCoeff {p : ℕ} [Fact p.Prime] :
    ∃ v : AbsoluteValue (PadicAlgCl p)[X] ℝ, IsNonarchimedean v ∧
      ∀ P : (PadicAlgCl p)[X], (∀ n, ‖P.coeff n‖ ≤ v P) ∧ ∃ n, v P = ‖P.coeff n‖ := by
  have hna := isNonarchimedeanInProof_8 p
  have hI := gaussNorm_isAbsoluteValue (v := absoluteValuePadicAlgCl p) (c := 1) hna one_pos
  refine ⟨IsAbsoluteValue.toAbsoluteValue (gaussNorm (absoluteValuePadicAlgCl p) 1), ?_, ?_⟩
  · exact isNonarchimedean_gaussNorm (absoluteValuePadicAlgCl p) hna zero_le_one
  · intro P
    refine ⟨fun n => ?_, ?_⟩
    · have h := P.le_gaussNorm (absoluteValuePadicAlgCl p) zero_le_one n
      simpa [normIdentity_92] using h
    · obtain ⟨n, hn⟩ := P.exists_eq_gaussNorm (absoluteValuePadicAlgCl p) 1
      exact ⟨n, by simpa [normIdentity_92] using hn⟩

theorem algebraMapIdentity_606 {K : Type} [Field K] (v : AbsoluteValue K[X] ℝ) {P Q : K[X]}
    (hQ : Q ≠ 0) :
    v (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q).num /
      v (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q).denom = v P / v Q := by
  set f := algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q with hf
  have hd := RatFunc.denom_ne_zero f
  have hQ' : algebraMap K[X] (RatFunc K) Q ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective K)]
  have hd' : algebraMap K[X] (RatFunc K) f.denom ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective K)]
  have h1 : algebraMap K[X] (RatFunc K) f.num / algebraMap K[X] (RatFunc K) f.denom =
      algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q := RatFunc.num_div_denom f
  rw [div_eq_div_iff hd' hQ', ← map_mul, ← map_mul] at h1
  have h2 := RatFunc.algebraMap_injective K h1
  have h3 : v f.num * v Q = v P * v f.denom := by rw [← map_mul, ← map_mul, h2]
  rw [div_eq_div_iff (v.pos hd).ne' (v.pos hQ).ne']
  exact h3


theorem isNonarchimedeanIdentity_5 {K : Type} [Field K] (v : AbsoluteValue K[X] ℝ) (hvImpl : IsNonarchimedean v) :
    ∃ v' : AbsoluteValue (RatFunc K) ℝ, IsNonarchimedean v' ∧
      ∀ P : K[X], v' (algebraMap K[X] (RatFunc K) P) = v P := by
  let g : RatFunc K → ℝ := fun f => v f.num / v f.denom
  have hg : ∀ P Q : K[X], Q ≠ 0 →
      g (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) = v P / v Q :=
    fun P Q hQ => algebraMapIdentity_606 v hQ
  have hrep : ∀ x : RatFunc K, ∃ a b : K[X], b ≠ 0 ∧
      x = algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b :=
    fun x => ⟨x.num, x.denom, RatFunc.denom_ne_zero x, (RatFunc.num_div_denom x).symm⟩
  have hNeInProof : ∀ b : K[X], b ≠ 0 → algebraMap K[X] (RatFunc K) b ≠ 0 := fun b hb => by
    rwa [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective K)]
  have hnn : ∀ x, 0 ≤ g x := fun x => div_nonneg (v.nonneg _) (v.nonneg _)
  have hmul : ∀ x y, g (x * y) = g x * g y := by
    intro x y
    obtain ⟨a, b, hb, rfl⟩ := hrep x
    obtain ⟨c, d, hd, rfl⟩ := hrep y
    rw [div_mul_div_comm, ← map_mul (algebraMap K[X] (RatFunc K)),
      ← map_mul (algebraMap K[X] (RatFunc K)), hg _ _ (mul_ne_zero hb hd), hg _ _ hb,
      hg _ _ hd, map_mul v, map_mul v, div_mul_div_comm]
  have hzeroImpl : ∀ x, g x = 0 ↔ x = 0 := by
    intro x
    have hd := v.pos (RatFunc.denom_ne_zero x)
    change v x.num / v x.denom = 0 ↔ x = 0
    rw [div_eq_zero_iff, or_iff_left hd.ne', AbsoluteValue.eq_zero, RatFunc.num_eq_zero_iff]
  have hna : ∀ x y, g (x + y) ≤ g x ⊔ g y := by
    intro x y
    obtain ⟨a, b, hb, rfl⟩ := hrep x
    obtain ⟨c, d, hd, rfl⟩ := hrep y
    rw [div_add_div _ _ (hNeInProof b hb) (hNeInProof d hd), ← map_mul (algebraMap K[X] (RatFunc K)),
      ← map_mul (algebraMap K[X] (RatFunc K)), ← map_mul (algebraMap K[X] (RatFunc K)),
      ← map_add, hg _ _ (mul_ne_zero hb hd), hg _ _ hb, hg _ _ hd, map_mul v]
    have hb' := v.pos hb
    have hd' := v.pos hd
    rw [div_le_iff₀ (mul_pos hb' hd')]
    refine (hvImpl _ _).trans (max_le ?_ ?_)
    · calc v (a * d) = v a / v b * (v b * v d) := by rw [map_mul v]; field_simp
        _ ≤ (v a / v b ⊔ v c / v d) * (v b * v d) :=
          mul_le_mul_of_nonneg_right le_sup_left (mul_pos hb' hd').le
    · calc v (b * c) = v c / v d * (v b * v d) := by rw [map_mul v]; field_simp
        _ ≤ (v a / v b ⊔ v c / v d) * (v b * v d) :=
          mul_le_mul_of_nonneg_right le_sup_right (mul_pos hb' hd').le
  refine ⟨{ toFun := g
            map_mul' := hmul
            nonneg' := hnn
            eq_zero' := hzeroImpl
            add_le' := fun x y => (hna x y).trans
              (max_le (le_add_of_nonneg_right (hnn y)) (le_add_of_nonneg_left (hnn x))) },
    fun x y => hna x y, fun P => ?_⟩
  change v (algebraMap K[X] (RatFunc K) P).num / v (algebraMap K[X] (RatFunc K) P).denom = v P
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one v, div_one]

theorem normLeMax_22 {E : Type} [Field E] (v : AbsoluteValue E ℝ) (hvImpl : IsNonarchimedean v) :
    ∃ (L : Type) (_ : NormedField L) (_ : CompleteSpace L) (f : E →+* L),
      (∀ x, ‖f x‖ = v x) ∧ ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  refine ⟨UniformSpace.Completion (WithAbs v), inferInstance, inferInstance,
    UniformSpace.Completion.coeRingHom.comp (WithAbs.equiv v).symm.toRingHom, ?_, ?_⟩
  · intro x
    change ‖((WithAbs.toAbs v x : WithAbs v) : UniformSpace.Completion (WithAbs v))‖ = v x
    rw [UniformSpace.Completion.norm_coe]
    rfl
  · intro x y
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih a b =>
      rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact hvImpl a.ofAbs b.ofAbs

theorem transcendentalEqMax {p : ℕ} [Fact p.Prime] {L : Type} [NormedField L] [Algebra (PadicAlgCl p) L]
    {T : L} (hT : ∀ P : (PadicAlgCl p)[X],
      (∀ n, ‖P.coeff n‖ ≤ ‖aeval T P‖) ∧ ∃ n, ‖aeval T P‖ = ‖P.coeff n‖)
    {a ρ : PadicAlgCl p} (hρ : ρ ≠ 0) :
    Transcendental (PadicAlgCl p) (algebraMap _ L a + algebraMap _ L ρ * T) ∧
      ‖algebraMap _ L a + algebraMap _ L ρ * T‖ = max ‖a‖ ‖ρ‖ := by
  set Q : (PadicAlgCl p)[X] := C a + C ρ * X with hQ
  have hLogLePow_11 : aeval T Q = algebraMap _ L a + algebraMap _ L ρ * T := by
    simp [hQ]
  have hc : ∀ n, Q.coeff n = if n = 0 then a else if n = 1 then ρ else 0 := by
    intro n
    rcases n with _ | _ | n <;> simp [hQ, coeff_C, coeff_X]
  refine ⟨?_, ?_⟩
  · rintro ⟨P, hP0, hP⟩
    have hcomp : aeval T (P.comp Q) = 0 := by
      rw [aeval_comp, hLogLePow_11]
      exact hP
    have hNeInProof : P.comp Q ≠ 0 := by
      rw [Ne, comp_eq_zero_iff]
      rintro (h | ⟨_, h⟩)
      · exact hP0 h
      · have h1 := congrArg (fun R => R.coeff 1) h
        simp only [coeff_C, hc] at h1
        exact hρ (by simpa using h1)
    apply hNeInProof
    ext n
    have h := (hT (P.comp Q)).1 n
    rw [hcomp, norm_zero] at h
    simpa using norm_le_zero_iff.mp h
  · rw [← hLogLePow_11]
    obtain ⟨hle, n, hn⟩ := hT Q
    apply le_antisymm
    · rw [hn, hc n]
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
      · simp
    · refine max_le ?_ ?_
      · simpa [hc] using hle 0
      · simpa [hc] using hle 1

theorem sumLeR_4 {L : Type} [NormedField L] (hu : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {ι : Type} (s : Finset ι) (f : ι → L) {r : ℝ} (hr : 0 ≤ r) (hf : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem normBoundInProof_108 {L : Type} [NormedField L]
    (hu : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {μ : ℝ} {ξ ζ : L} (hξ : ‖ξ‖ ≤ μ) (hζ : ‖ζ‖ ≤ μ)
    (n : ℕ) : ‖ξ ^ (n + 1) - ζ ^ (n + 1)‖ ≤ ‖ξ - ζ‖ * μ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hμ : 0 ≤ μ := (norm_nonneg _).trans hξ
    have he : ξ ^ (n + 1 + 1) - ζ ^ (n + 1 + 1) =
        ξ * (ξ ^ (n + 1) - ζ ^ (n + 1)) + (ξ - ζ) * ζ ^ (n + 1) := by ring
    rw [he]
    refine (hu _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖ξ‖ * ‖ξ ^ (n + 1) - ζ ^ (n + 1)‖ ≤ μ * (‖ξ - ζ‖ * μ ^ n) :=
            mul_le_mul hξ ih (norm_nonneg _) hμ
        _ = ‖ξ - ζ‖ * μ ^ (n + 1) := by ring
    · rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hζ _) (norm_nonneg _)

theorem mvPolynomialIdentity_681 {p : ℕ} [Fact p.Prime] {L : Type} [NormedField L] [CompleteSpace L]
    [Algebra (PadicAlgCl p) L] (hL : ∀ t : PadicAlgCl p, ‖algebraMap (PadicAlgCl p) L t‖ = ‖t‖)
    (hu : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (hzeroImpl : ‖Φ.coeff 0‖ < 1)
    (honeImpl : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) {x y : L} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ∃ ξ : L, ξ = MvPolynomial.aeval ![x, y, ξ] Φ ∧ ‖ξ‖ < 1 := by
  set μ : ℝ := max ‖Φ.coeff 0‖ (max ‖x‖ ‖y‖) with fractionalIdeal_5
  set lam : ℝ := max μ ‖Φ.coeff (Finsupp.single 2 1)‖ with hLamExp
  have hμ1 : μ < 1 := max_lt hzeroImpl (max_lt hx hy)
  have hLamLeOne : lam < 1 := max_lt hμ1 honeImpl
  have hμ0 : 0 ≤ μ := (norm_nonneg _).trans (le_max_left _ _)
  have hNormEqLeMaxLeft : ‖x‖ ≤ μ := (le_max_left _ _).trans (le_max_right _ _)
  have hNormEqLeMaxRight : ‖y‖ ≤ μ := (le_max_right _ _).trans (le_max_right _ _)
  have hPowIdentity_49 : ‖Φ.coeff 0‖ ≤ μ := le_max_left _ _
  have hLamEqLeMaxLeft : μ ≤ lam := le_max_left _ _
  have hCoeffEqLeMaxRight : ‖Φ.coeff (Finsupp.single 2 1)‖ ≤ lam := le_max_right _ _
  have hLamNonneg_2 : 0 ≤ lam := hμ0.trans hLamEqLeMaxLeft
  let f : L → L := fun ξ => MvPolynomial.aeval ![x, y, ξ] Φ
  have hf : ∀ ξ, f ξ = ∑ d ∈ Φ.support, algebraMap (PadicAlgCl p) L (Φ.coeff d) *
      (x ^ d 0 * y ^ d 1 * ξ ^ d 2) := by
    intro ξ
    simp [f, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_three]
  have hmaps : ∀ ξ : L, ‖ξ‖ ≤ μ → ‖f ξ‖ ≤ μ := by
    intro ξ hξ
    rw [hf]
    refine sumLeR_4 hu _ _ hμ0 fun d _ => ?_
    rw [norm_mul, hL, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    by_cases hd : d = 0
    · subst hd
      simpa using hPowIdentity_49
    · have hs : d 0 + d 1 + d 2 ≠ 0 := by
        intro h
        apply hd
        ext i
        fin_cases i <;> simp <;> omega
      calc ‖Φ.coeff d‖ * (‖x‖ ^ d 0 * ‖y‖ ^ d 1 * ‖ξ‖ ^ d 2)
          ≤ 1 * (μ ^ d 0 * μ ^ d 1 * μ ^ d 2) := by
            gcongr
            exact hint d
        _ = μ ^ (d 0 + d 1 + d 2) := by ring
        _ ≤ μ := pow_le_of_le_one hμ0 hμ1.le hs
  have hlip : ∀ ξ ζ : L, ‖ξ‖ ≤ μ → ‖ζ‖ ≤ μ → ‖f ξ - f ζ‖ ≤ lam * ‖ξ - ζ‖ := by
    intro ξ ζ hξ hζ
    rw [hf, hf, ← Finset.sum_sub_distrib]
    refine sumLeR_4 hu _ _ (mul_nonneg hLamNonneg_2 (norm_nonneg _)) fun d _ => ?_
    rw [← mul_sub, norm_mul, hL, ← mul_sub, norm_mul, norm_mul, norm_pow, norm_pow]
    cases hk : d 2 with
    | zero =>
      rw [pow_zero, pow_zero, sub_self, norm_zero, mul_zero, mul_zero]
      exact mul_nonneg hLamNonneg_2 (norm_nonneg _)
    | succ k =>
      have hp := normBoundInProof_108 hu hξ hζ k
      calc ‖Φ.coeff d‖ * (‖x‖ ^ d 0 * ‖y‖ ^ d 1 * ‖ξ ^ (k + 1) - ζ ^ (k + 1)‖)
          ≤ ‖Φ.coeff d‖ * (μ ^ d 0 * μ ^ d 1 * (‖ξ - ζ‖ * μ ^ k)) := by gcongr
        _ = (‖Φ.coeff d‖ * μ ^ (d 0 + d 1 + k)) * ‖ξ - ζ‖ := by ring
        _ ≤ lam * ‖ξ - ζ‖ := by
          gcongr
          by_cases he : d 0 + d 1 + k = 0
          · have hd : d = Finsupp.single 2 1 := by
              ext i
              fin_cases i <;> simp <;> omega
            rw [he, pow_zero, mul_one, hd]
            exact hCoeffEqLeMaxRight
          · calc ‖Φ.coeff d‖ * μ ^ (d 0 + d 1 + k) ≤ 1 * μ :=
                mul_le_mul (hint d) (pow_le_of_le_one hμ0 hμ1.le he) (by positivity) zero_le_one
              _ ≤ lam := by rw [one_mul]; exact hLamEqLeMaxLeft
  let B : Set L := Metric.closedBall (0 : L) μ
  have hB : ∀ ξ : L, ξ ∈ B ↔ ‖ξ‖ ≤ μ := fun ξ => mem_closedBall_zero_iff
  have : CompleteSpace B :=
    completeSpace_coe_iff_isComplete.mpr Metric.isClosed_closedBall.isComplete
  have : Nonempty B := ⟨⟨0, (hB 0).2 (by simpa using hμ0)⟩⟩
  let g : B → B := fun ξ => ⟨f ξ, (hB _).2 (hmaps ξ ((hB _).1 ξ.2))⟩
  have hK : ContractingWith (⟨lam, hLamNonneg_2⟩ : NNReal) g := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    · exact NNReal.coe_lt_coe.mp (by rw [NNReal.coe_one]; exact hLamLeOne)
    · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      exact hlip a b ((hB _).1 a.2) ((hB _).1 b.2)
  let hOneIdentity_16 : B := ContractingWith.fixedPoint g hK
  have hfix : g hOneIdentity_16 = hOneIdentity_16 := ContractingWith.fixedPoint_isFixedPt hK
  refine ⟨(hOneIdentity_16 : L), ?_, lt_of_le_of_lt ((hB _).1 hOneIdentity_16.2) hμ1⟩
  exact (congrArg Subtype.val hfix).symm

theorem mvPolynomialEqSupport_20 {K F : Type} [Field K] [Field F] [Algebra K F]
    (Φ : MvPolynomial (Fin 3) K) (a b : F) :
    (MvPolynomial.aeval ![C a, C b, X] Φ : F[X]).coeff 1 =
      ∑ m ∈ Φ.support.filter (fun m => m 2 = 1),
        algebraMap K F (Φ.coeff m) * a ^ m 0 * b ^ m 1 := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq',
    finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Polynomial.algebraMap_apply, ← C_pow, ← mul_assoc, ← C_mul,
    coeff_C_mul_X_pow]
  by_cases h : m 2 = 1
  · simp [h]
  · simp [h, Ne.symm h]

theorem mvPolynomialNeZero_70 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) :
    (X - MvPolynomial.aeval ![C z, C (algebraMap _ F c / z), X] Φ : F[X]) ≠ 0 := by
  intro h
  have hz : z ≠ 0 := fun h0 => hE.free (h0 ▸ isAlgebraic_zero)
  have h1 := congrArg (fun P : F[X] => P.coeff 1) h
  simp only [coeff_sub, coeff_X_one, coeff_zero, mvPolynomialEqSupport_20] at h1
  set S := Φ.support.filter (fun m => m 2 = 1) with hSdef
  set N := S.sum (fun m => m 1) with hXIdentity_2
  have hle : ∀ m ∈ S, m 1 ≤ N := fun m hm =>
    Finset.single_le_sum (f := fun m : Fin 3 →₀ ℕ => m 1) (fun _ _ => Nat.zero_le _) hm
  set Q : (PadicAlgCl p)[X] :=
    X ^ N - ∑ m ∈ S, C (Φ.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1)) with hQEqAdd
  have hQ : aeval z Q = 0 := by
    have e : ∑ m ∈ S, algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 *
        (algebraMap (PadicAlgCl p) F c / z) ^ m 1 = 1 := by linear_combination -h1
    have htermImpl : ∀ m ∈ S, aeval z (C (Φ.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1))) =
        z ^ N * (algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 *
          (algebraMap (PadicAlgCl p) F c / z) ^ m 1) := by
      intro m hm
      have integerInProof_16 : z ^ N = z ^ m 1 * z ^ (N - m 1) := by
        rw [← pow_add, Nat.add_sub_cancel' (hle m hm)]
      rw [integerInProof_16, map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow, pow_add, div_pow]
      field_simp
    rw [hQEqAdd, map_sub, map_pow, aeval_X, map_sum, Finset.sum_congr rfl htermImpl, ← Finset.mul_sum,
      e, mul_one, sub_self]
  have hAevalGtElim : Q = 0 := by
    by_contra hNeInProof
    exact hE.free ⟨Q, hNeInProof, hQ⟩
  have hN := congrArg (fun P : (PadicAlgCl p)[X] => P.coeff N) hAevalGtElim
  simp only [hQEqAdd, coeff_sub, coeff_X_pow_self, finsetSum_coeff, coeff_C_mul_X_pow,
    coeff_zero] at hN
  have hlt : ‖∑ m ∈ S, (if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0)‖ < 1 := by
    rcases S.eq_empty_or_nonempty with hS | hS
    · simp [hS]
    obtain ⟨m, hm, hle'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hS
      (fun m => if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0)
    refine lt_of_le_of_lt hle' ?_
    split_ifs with hc
    · have hm2Impl : m 2 = 1 := (Finset.mem_filter.mp hm).2
      have h01Impl : m 0 = m 1 := by have := hle m hm; omega
      rcases Nat.eq_zero_or_pos (m 1) with h0 | hpos
      · have hm1 : m = Finsupp.single 2 1 := by
          ext i
          fin_cases i <;> simp [h0, h01Impl, hm2Impl]
        rw [h0, pow_zero, mul_one, hm1]
        exact hE.one
      · rw [norm_mul, norm_pow]
        calc ‖Φ.coeff m‖ * ‖c‖ ^ m 1 ≤ 1 * ‖c‖ ^ m 1 :=
              mul_le_mul_of_nonneg_right (hE.int m) (by positivity)
          _ < 1 := by
            rw [one_mul]
            exact pow_lt_one₀ (norm_nonneg _) hE.thin hpos.ne'
    · simp
  have hs : ∑ m ∈ S, (if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0) = 1 := by
    linear_combination -hN
  rw [hs, norm_one] at hlt
  exact lt_irrefl _ hlt

theorem adjoinSimpleEqZ {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} (hz : Transcendental (PadicAlgCl p) z) {L : Type} [Field L] [Algebra (PadicAlgCl p) L]
    {Z : L} (hZImpl : Transcendental (PadicAlgCl p) Z) :
    ∃ ψ : (PadicAlgCl p)⟮z⟯ →ₐ[PadicAlgCl p] L, ψ (AdjoinSimple.gen (PadicAlgCl p) z) = Z := by
  refine ⟨(IntermediateField.val _).comp
    ((RatFunc.algEquivOfTranscendental Z hZImpl).toAlgHom.comp
      (RatFunc.algEquivOfTranscendental z hz).symm.toAlgHom), ?_⟩
  have h1 : (RatFunc.algEquivOfTranscendental z hz).symm (AdjoinSimple.gen (PadicAlgCl p) z) =
      RatFunc.X := by
    have := RatFunc.algEquivOfTranscendental_symm_aeval z hz (X : (PadicAlgCl p)[X])
    rw [aeval_X] at this
    rw [this, RatFunc.algebraMap_X]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, h1]
  exact RatFunc.algEquivOfTranscendental_X Z hZImpl

theorem mvPolynomialIdentity_458 {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (σ : A →ₐ[R] B) (Φ : MvPolynomial (Fin 3) R) (x y : A) :
    (X - MvPolynomial.aeval ![C x, C y, X] Φ : A[X]).map (σ : A →+* B) =
      X - MvPolynomial.aeval ![C (σ x), C (σ y), X] Φ := by
  rw [Polynomial.map_sub, map_X]
  congr 1
  have h := congrArg (fun q => q Φ)
    (MvPolynomial.comp_aeval ![C x, C y, X] (Polynomial.mapAlgHom σ))
  simp only [AlgHom.comp_apply, coe_mapAlgHom] at h
  rw [h]
  refine congrArg (fun f => MvPolynomial.aeval f Φ) ?_
  funext i
  fin_cases i <;> simp

theorem mvPolynomialIdentity_492 {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (Φ : MvPolynomial (Fin 3) R) (a b ξ : B) :
    (X - MvPolynomial.aeval ![C a, C b, X] Φ : B[X]).eval ξ =
      ξ - MvPolynomial.aeval ![a, b, ξ] Φ := by
  rw [eval_sub, eval_X]
  congr 1
  have h := congrArg (fun q => q Φ)
    (MvPolynomial.comp_aeval ![C a, C b, X] ((Polynomial.aeval ξ).restrictScalars R))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, coe_aeval_eq_eval] at h
  rw [h]
  refine congrArg (fun f => MvPolynomial.aeval f Φ) ?_
  funext i
  fin_cases i <;> simp

theorem adjoinSimpleIdentity {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    (hf : (X - MvPolynomial.aeval ![C z, C (algebraMap _ F c / z), X] Φ : F[X]) ≠ 0)
    {L : Type} [Field L] [Algebra (PadicAlgCl p) L] (ψ : (PadicAlgCl p)⟮z⟯ →ₐ[PadicAlgCl p] L)
    {ξ : L} (hξ : ξ = MvPolynomial.aeval ![ψ (AdjoinSimple.gen (PadicAlgCl p) z),
      algebraMap _ L c / ψ (AdjoinSimple.gen (PadicAlgCl p) z), ξ] Φ) :
    ∃ φ : F →ₐ[PadicAlgCl p] L, φ z = ψ (AdjoinSimple.gen (PadicAlgCl p) z) ∧ φ η = ξ := by
  classical
  let padicAlgClToRingHom : Algebra (PadicAlgCl p)⟮z⟯ L := ψ.toRingHom.toAlgebra
  have : IsScalarTower (PadicAlgCl p) (PadicAlgCl p)⟮z⟯ L :=
    IsScalarTower.of_algebraMap_eq fun k => (ψ.commutes k).symm
  set g := AdjoinSimple.gen (PadicAlgCl p) z with hg
  set submoduleZMod : ((PadicAlgCl p)⟮z⟯)[X] :=
    X - MvPolynomial.aeval ![C g, C (algebraMap (PadicAlgCl p) (PadicAlgCl p)⟮z⟯ c / g), X] Φ
    with hfE
  have hgzImpl : algebraMap (PadicAlgCl p)⟮z⟯ F g = z := AdjoinSimple.algebraMap_gen _ z
  have hF : submoduleZMod.map (algebraMap (PadicAlgCl p)⟮z⟯ F) =
      (X - MvPolynomial.aeval ![C z, C (algebraMap _ F c / z), X] Φ : F[X]) := by
    have h := mvPolynomialIdentity_458 (IsScalarTower.toAlgHom (PadicAlgCl p) (PadicAlgCl p)⟮z⟯ F) Φ g
      (algebraMap (PadicAlgCl p) (PadicAlgCl p)⟮z⟯ c / g)
    rw [IsScalarTower.coe_toAlgHom] at h
    rw [hfE, h]
    simp only [IsScalarTower.toAlgHom_apply, map_div₀, hgzImpl,
      ← IsScalarTower.algebraMap_apply]
  have hL : submoduleZMod.map (algebraMap (PadicAlgCl p)⟮z⟯ L) =
      (X - MvPolynomial.aeval ![C (ψ g), C (algebraMap _ L c / ψ g), X] Φ : L[X]) := by
    have h := mvPolynomialIdentity_458 ψ Φ g (algebraMap (PadicAlgCl p) (PadicAlgCl p)⟮z⟯ c / g)
    rw [map_div₀ ψ, AlgHom.commutes] at h
    exact h
  have oneLeExpExp : aeval η submoduleZMod = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hF, mvPolynomialIdentity_492, ← hE.root, sub_self]
  have hNeInProof : submoduleZMod ≠ 0 := fun h => hf (by rw [← hF, h, Polynomial.map_zero])
  have hdegImpl : submoduleZMod.natDegree = finrank (PadicAlgCl p)⟮z⟯ F := by
    rw [← natDegree_map_eq_of_injective (algebraMap (PadicAlgCl p)⟮z⟯ F).injective, hF]
    exact hE.least
  have hpos : 0 < finrank (PadicAlgCl p)⟮z⟯ F := by
    rw [← hdegImpl]
    apply Nat.pos_of_ne_zero
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0] at oneLeExpExp hNeInProof
    rw [aeval_C, map_eq_zero_iff _ (algebraMap (PadicAlgCl p)⟮z⟯ F).injective] at oneLeExpExp
    exact hNeInProof (by rw [oneLeExpExp, map_zero])
  have : FiniteDimensional (PadicAlgCl p)⟮z⟯ F := FiniteDimensional.of_finrank_pos hpos
  have hint : IsIntegral (PadicAlgCl p)⟮z⟯ η := IsIntegral.of_finite _ η
  have htop : ((PadicAlgCl p)⟮z⟯)⟮η⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective (PadicAlgCl p)
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact hE.gen
  have hminImpl : (minpoly (PadicAlgCl p)⟮z⟯ η).natDegree = finrank (PadicAlgCl p)⟮z⟯ F := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  obtain ⟨q, hq⟩ := minpoly.dvd (PadicAlgCl p)⟮z⟯ η oneLeExpExp
  have hq0Impl : q ≠ 0 := by
    rintro rfl
    exact hNeInProof (by rw [hq, mul_zero])
  have hPolynomialIntegral : q.natDegree = 0 := by
    have h := congrArg natDegree hq
    rw [natDegree_mul (minpoly.ne_zero hint) hq0Impl, hdegImpl, hminImpl] at h
    omega
  have hMinpolyEqBy_9 : ξ ∈ (minpoly (PadicAlgCl p)⟮z⟯ η).aroots L := by
    rw [mem_aroots']
    refine ⟨Polynomial.map_ne_zero (minpoly.ne_zero hint), ?_⟩
    have h1 : aeval ξ submoduleZMod = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, hL, mvPolynomialIdentity_492, ← hξ, sub_self]
    rw [hq, eq_C_of_natDegree_eq_zero hPolynomialIntegral, map_mul, aeval_C, mul_eq_zero] at h1
    refine h1.resolve_right ?_
    rw [map_eq_zero_iff _ (algebraMap (PadicAlgCl p)⟮z⟯ L).injective]
    intro h
    exact hq0Impl (by rw [eq_C_of_natDegree_eq_zero hPolynomialIntegral, h, C_0])
  let e := (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  let toOverBaseChange : ((PadicAlgCl p)⟮z⟯)⟮η⟯ →ₐ[(PadicAlgCl p)⟮z⟯] L :=
    (algHomAdjoinIntegralEquiv (PadicAlgCl p)⟮z⟯ hint).symm ⟨ξ, hMinpolyEqBy_9⟩
  let isFractionRingLift : F →ₐ[(PadicAlgCl p)⟮z⟯] L := toOverBaseChange.comp e.symm.toAlgHom
  have hgen : e.symm η = AdjoinSimple.gen (PadicAlgCl p)⟮z⟯ η := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    rfl
  refine ⟨isFractionRingLift.restrictScalars (PadicAlgCl p), ?_, ?_⟩
  · have h := isFractionRingLift.commutes g
    rw [hgzImpl] at h
    rw [AlgHom.restrictScalars_apply, h]
    rfl
  · rw [AlgHom.restrictScalars_apply]
    show toOverBaseChange (e.symm η) = ξ
    rw [hgen]
    exact algHomAdjoinIntegralEquiv_symm_apply_gen _ hint _

def multiplicativeOfAdd_14 (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem valueNeZero_436 (r : ℝ) : multiplicativeOfAdd_14 r ≠ 0 := WithZero.coe_ne_zero

theorem iffUnfoldWithZero_4 (r s : ℝ) : multiplicativeOfAdd_14 r ≤ multiplicativeOfAdd_14 s ↔ r ≤ s := by
  unfold multiplicativeOfAdd_14
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩

theorem addEqMul_54 (r s : ℝ) :
    multiplicativeOfAdd_14 (r + s) = multiplicativeOfAdd_14 r * multiplicativeOfAdd_14 s := by
  unfold multiplicativeOfAdd_14
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2

theorem primrecSuccIdentity_200 (r : ℝ) :
    logLeNatAbs (multiplicativeOfAdd_14 r) = r ∧ primrecSucc (multiplicativeOfAdd_14 r) = 0 := by
  unfold multiplicativeOfAdd_14 logLeNatAbs primrecSucc
  simp

def logInProof_146 {F L : Type} [Field F] [NormedField L] (φ : F →+* L) (g : F) : Γ :=
  if g = 0 then 0 else multiplicativeOfAdd_14 (Real.log ‖φ g‖)

theorem logIffNorm {F L : Type} [Field F] [NormedField L] (φ : F →+* L) (g h : F) :
    logInProof_146 φ g ≤ logInProof_146 φ h ↔ ‖φ g‖ ≤ ‖φ h‖ := by
  unfold logInProof_146
  by_cases hg : g = 0
  · subst hg
    simp
  by_cases hh : h = 0
  · subst hh
    have : 0 < ‖φ g‖ := norm_pos_iff.mpr ((map_ne_zero φ).mpr hg)
    simp only [hg, ite_false, ite_true, map_zero, norm_zero]
    constructor
    · intro h1
      exact absurd (le_zero_iff.mp h1) (valueNeZero_436 _)
    · intro h1
      linarith
  · simp only [hg, hh, ite_false]
    rw [iffUnfoldWithZero_4]
    exact Real.log_le_log_iff (norm_pos_iff.mpr ((map_ne_zero φ).mpr hg))
      (norm_pos_iff.mpr ((map_ne_zero φ).mpr hh))

theorem primrecSuccIffNorm {F L : Type} [Field F] [NormedField L] (φ : F →+* L)
    (hu : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖) :
    ∃ w : Valuation F Γ, (∀ g, primrecSucc (w g) = 0) ∧ (∀ g, logLeNatAbs (w g) = Real.log ‖φ g‖) ∧
      ∀ g h, w g ≤ w h ↔ ‖φ g‖ ≤ ‖φ h‖ := by
  refine ⟨{ toFun := logInProof_146 φ
            map_zero' := by simp [logInProof_146]
            map_one' := by
              simp only [logInProof_146, one_ne_zero, ite_false, map_one, norm_one, Real.log_one]
              rfl
            map_mul' := ?_
            map_add_le_max' := ?_ }, ?_, ?_, ?_⟩
  · intro g h
    simp only [logInProof_146]
    by_cases hg : g = 0
    · simp [hg]
    by_cases hh : h = 0
    · simp [hh]
    rw [if_neg (mul_ne_zero hg hh), if_neg hg, if_neg hh, map_mul, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr ((map_ne_zero φ).mpr hg))
        (norm_ne_zero_iff.mpr ((map_ne_zero φ).mpr hh)), addEqMul_54]
  · intro g h
    show logInProof_146 φ (g + h) ≤ max (logInProof_146 φ g) (logInProof_146 φ h)
    rw [le_max_iff, logIffNorm, logIffNorm]
    have := hu (φ g) (φ h)
    rw [← map_add] at this
    exact le_max_iff.mp this
  · intro g
    show primrecSucc (logInProof_146 φ g) = 0
    unfold logInProof_146
    split_ifs
    · simp [primrecSucc]
    · exact (primrecSuccIdentity_200 _).2
  · intro g
    show logLeNatAbs (logInProof_146 φ g) = Real.log ‖φ g‖
    unfold logInProof_146
    split_ifs with hg
    · simp [logLeNatAbs, hg]
    · exact (primrecSuccIdentity_200 _).1
  · exact logIffNorm φ

theorem padicAlgClEqCoeff (p : ℕ) [Fact p.Prime] :
    ∃ (L : Type) (_ : NormedField L) (_ : CompleteSpace L) (_ : Algebra (PadicAlgCl p) L) (T : L),
      (∀ t : PadicAlgCl p, ‖algebraMap (PadicAlgCl p) L t‖ = ‖t‖) ∧
      (∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖) ∧
      ∀ P : (PadicAlgCl p)[X], (∀ n, ‖P.coeff n‖ ≤ ‖aeval T P‖) ∧ ∃ n, ‖aeval T P‖ = ‖P.coeff n‖ := by
  obtain ⟨v0, hv0Impl, hP0⟩ := isNonarchimedeanEqCoeff (p := p)
  obtain ⟨v, hvImpl, mvPolynomialInProof_37⟩ := isNonarchimedeanIdentity_5 v0 hv0Impl
  have hP : ∀ P : (PadicAlgCl p)[X],
      (∀ n, ‖P.coeff n‖ ≤ v (algebraMap _ (RatFunc (PadicAlgCl p)) P)) ∧
        ∃ n, v (algebraMap _ (RatFunc (PadicAlgCl p)) P) = ‖P.coeff n‖ := fun P => by
    rw [mvPolynomialInProof_37]
    exact hP0 P
  obtain ⟨L, iN, iC, f, hf, hu⟩ := normLeMax_22 v hvImpl
  let _ : Algebra (PadicAlgCl p) L :=
    (f.comp (algebraMap (PadicAlgCl p) (RatFunc (PadicAlgCl p)))).toAlgebra
  have hC : ∀ t : PadicAlgCl p, algebraMap (PadicAlgCl p) L t =
      f (algebraMap _ (RatFunc (PadicAlgCl p)) (C t)) := by
    intro t
    rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
    rfl
  have key : ∀ P : (PadicAlgCl p)[X],
      aeval (f RatFunc.X) P = f (algebraMap _ (RatFunc (PadicAlgCl p)) P) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
    | monomial n t =>
      rw [aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
        RatFunc.algebraMap_X, hC]
  refine ⟨L, iN, iC, inferInstance, f RatFunc.X, ?_, hu, ?_⟩
  · intro t
    obtain ⟨h1, n, h2⟩ := hP (C t)
    rw [hC, hf]
    refine le_antisymm ?_ ?_
    · rw [h2, coeff_C]
      split_ifs <;> simp
    · simpa using h1 0
  · intro P
    rw [key, hf]
    exact hP P

end existsValuation_5

theorem existsValuation_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {a ρ : PadicAlgCl p} (ha : IntegralIdentityLogCondition c a ρ) :
    ∃ w : Valuation F Γ, MvPolynomialCardCondition_27 z η a ρ w := by
  classical
  obtain ⟨L, _, _, _, T, hL, hu, hT⟩ := existsValuation_5.padicAlgClEqCoeff p
  have hρ : ρ ≠ 0 := ha.2.1
  obtain ⟨htrImpl, hZImpl⟩ := existsValuation_5.transcendentalEqMax hT (a := a) hρ
  have hr : max ‖a‖ ‖ρ‖ < 1 := by
    refine max_lt ?_ ha.2.2.1
    rcases ha.1 with h | h
    · exact h.1
    · simp [h]
  have hAlgebraMapEqBy_3 : 0 < ‖algebraMap (PadicAlgCl p) L a + algebraMap (PadicAlgCl p) L ρ * T‖ := by
    rw [hZImpl]
    exact lt_of_lt_of_le (norm_pos_iff.mpr hρ) (le_max_right _ _)
  have hy : ‖algebraMap (PadicAlgCl p) L c /
      (algebraMap (PadicAlgCl p) L a + algebraMap (PadicAlgCl p) L ρ * T)‖ < 1 := by
    rw [norm_div, hL, div_lt_one hAlgebraMapEqBy_3, hZImpl]
    exact ha.2.2.2
  obtain ⟨ξ, hξ, hValueEqZero_25⟩ := existsValuation_5.mvPolynomialIdentity_681 hL hu hE.int hE.zero hE.one (hZImpl ▸ hr) hy
  obtain ⟨ψ, hψ⟩ := existsValuation_5.adjoinSimpleEqZ hE.free htrImpl
  obtain ⟨φ, expInProof_152, hGInProof_13⟩ :=
    existsValuation_5.adjoinSimpleIdentity hE (existsValuation_5.mvPolynomialNeZero_70 hE) ψ (ξ := ξ) (by rw [hψ]; exact hξ)
  obtain ⟨w, hw0, hExistsValuationToRingHom, hValuationEqBy_2⟩ := existsValuation_5.primrecSuccIffNorm φ.toRingHom hu
  have hnorm : ∀ t : PadicAlgCl p, ‖φ (algebraMap _ F t)‖ = ‖t‖ := fun t => by
    rw [AlgHom.commutes, hL]
  have isIntegralIntermediateField_3 : algebraMap (PadicAlgCl p) L ρ ≠ 0 := by
    rw [← norm_pos_iff, hL]
    exact norm_pos_iff.mpr hρ
  have hAlgebraMapIdentity_140 : φ ((z - algebraMap _ F a) / algebraMap _ F ρ) = T := by
    rw [map_div₀, map_sub, AlgHom.commutes, AlgHom.commutes, expInProof_152, hψ, add_sub_cancel_left,
      mul_div_cancel_left₀ _ isIntegralIntermediateField_3]
  have hle : ∀ g h : F, w g ≤ w h ↔ ‖φ g‖ ≤ ‖φ h‖ := hValuationEqBy_2
  refine ⟨w, hw0, fun t => ?_, fun P => ?_, ?_⟩
  · rw [hExistsValuationToRingHom]
    exact congrArg Real.log (hnorm t)
  · have hAevalIdentity_13 : φ (aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) P) = aeval T P := by
      rw [← hAlgebraMapIdentity_140]
      exact (Polynomial.aeval_algHom_apply φ _ P).symm
    obtain ⟨h1, n, h2⟩ := hT P
    apply le_antisymm
    · have hn0Impl : w (aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) P) ≤
          w (algebraMap _ F (P.coeff n)) := by
        rw [hle, hAevalIdentity_13, hnorm, h2]
      by_cases hn : n ∈ P.support
      · exact hn0Impl.trans (Finset.le_sup (f := fun n => w (algebraMap _ F (P.coeff n))) hn)
      · rw [Polynomial.mem_support_iff, not_not] at hn
        rw [hn, map_zero, map_zero] at hn0Impl
        exact hn0Impl.trans zero_le
    · exact Finset.sup_le fun m _ => by
        rw [hle, hAevalIdentity_13, hnorm]
        exact h1 m
  · have h1 : ¬ w 1 ≤ w η := by
      rw [hle, map_one, hGInProof_13, norm_one]
      exact not_le.mpr hValueEqZero_25
    rw [map_one] at h1
    exact lt_of_not_ge h1

theorem multiplicativeIdentity_11 {γ : Γ} (h : γ ≠ 0) (ho : primrecSucc γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by
    simp only [primrecSucc, dif_neg h, WithZero.unzero_coe] at ho
    omega
  simp only [logLeNatAbs, dif_neg h, WithZero.unzero_coe]
  congr 1
  rw [← h2]
  rfl

theorem iffWithZeroCoeLeCoe_2 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : primrecSucc γ = 0) (h2 : primrecSucc δ = 0) :
    γ ≤ δ ↔ logLeNatAbs γ ≤ logLeNatAbs δ := by
  have e1 := multiplicativeIdentity_11 hγ h1
  have e2 := multiplicativeIdentity_11 hδ h2
  constructor
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff] at h
    simp only [ofLex_toLex] at h
    rcases h with h | h
    · exact h.le
    · exact h.1.le
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff]
    simp only [ofLex_toLex, le_refl, and_true]
    exact lt_or_eq_of_le h

theorem iffNotLe {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : primrecSucc γ = 0) (h2 : primrecSucc δ = 0) :
    γ < δ ↔ logLeNatAbs γ < logLeNatAbs δ := by
  rw [← not_le, ← not_le, iffWithZeroCoeLeCoe_2 hδ hγ h2 h1]

theorem powStrictBound_62 {γ ε : Γ} (h : γ < 1) (ho : primrecSucc γ = 0) (hε : ε ≠ 0) :
    ∃ N : ℕ, γ ^ N < ε := by
  by_cases h0 : γ = 0
  · exact ⟨1, by rw [h0, pow_one]; exact zero_lt_iff.mpr hε⟩
  have hr : logLeNatAbs γ < 0 := by
    have h1 : primrecSucc (1 : Γ) = 0 := by simp [primrecSucc]; rfl
    have hl : logLeNatAbs (1 : Γ) = 0 := by simp [logLeNatAbs]; rfl
    have := (iffNotLe h0 one_ne_zero ho h1).1 h
    rwa [hl] at this
  obtain ⟨e, rfl⟩ := WithZero.ne_zero_iff_exists.mp hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((ofLex (Multiplicative.toAdd e)).1 / logLeNatAbs γ)
  refine ⟨N, ?_⟩
  rw [multiplicativeIdentity_11 h0 ho, ← WithZero.coe_pow, WithZero.coe_lt_coe, ← ofAdd_nsmul,
    ← ofAdd_toAdd e, Multiplicative.ofAdd_lt, Prod.Lex.lt_iff]
  left
  have := (div_lt_iff_of_neg hr).1 hN
  simpa [nsmul_eq_mul] using this

theorem algebraMapBound_48 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} (h1 : ∀ g, primrecSucc (v g) = 0)
    (h2 : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖)
    {s t : PadicAlgCl p} (h : ‖s‖ ≤ ‖t‖) : v (algebraMap _ F s) ≤ v (algebraMap _ F t) := by
  by_cases hs : s = 0
  · simp [hs]
  have ht : t ≠ 0 := by
    rintro rfl
    exact hs (norm_le_zero_iff.1 (by simpa using h))
  rw [iffWithZeroCoeLeCoe_2 ((Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero _).2 hs))
    ((Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero _).2 ht)) (h1 _) (h1 _), h2, h2]
  exact Real.log_le_log (norm_pos_iff.2 hs) h

theorem algebraMapStrictBound_13 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} (h1 : ∀ g, primrecSucc (v g) = 0)
    (h2 : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖)
    {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) : v (algebraMap _ F s) < v (algebraMap _ F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at h
    exact (not_lt.2 (norm_nonneg s)) h
  by_cases hs : s = 0
  · simp only [hs, map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero _).2 ht))
  rw [iffNotLe ((Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero _).2 hs))
    ((Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero _).2 ht)) (h1 _) (h1 _), h2, h2]
  exact Real.log_lt_log (norm_pos_iff.2 hs) h

theorem algebraMapIdentity_597 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v v' : Valuation F Γ} (h1 : ∀ g, primrecSucc (v g) = 0)
    (h2 : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖)
    (h1Impl : ∀ g, primrecSucc (v' g) = 0)
    (h2' : ∀ t : PadicAlgCl p, logLeNatAbs (v' (algebraMap _ F t)) = Real.log ‖t‖)
    (t : PadicAlgCl p) : v (algebraMap _ F t) = v' (algebraMap _ F t) := by
  by_cases ht : t = 0
  · simp [ht]
  have a1 := (Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).2 ht)
  have a2 := (Valuation.ne_zero_iff v').2 ((_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).2 ht)
  apply le_antisymm
  · rw [iffWithZeroCoeLeCoe_2 a1 a2 (h1 _) (h1Impl _), h2, h2']
  · rw [iffWithZeroCoeLeCoe_2 a2 a1 (h1Impl _) (h1 _), h2, h2']

theorem aevalLeSupport_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} {y : F} (hy : v y ≤ 1) (P : (PadicAlgCl p)[X]) :
    v (aeval y P) ≤ P.support.sup fun n => v (algebraMap _ F (P.coeff n)) := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  apply Valuation.map_sum_le
  intro n hn
  rw [map_mul, map_pow]
  exact le_trans (mul_le_of_le_one_right' (pow_le_one' hy n))
    (Finset.le_sup (f := fun n => v (algebraMap _ F (P.coeff n))) hn)

theorem algebraMapEqOne_51 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ} (hw : MvPolynomialCardCondition_27 z η a ρ w) :
    w ((z - algebraMap _ F a) / algebraMap _ F ρ) = 1 := by
  have := hw.2.2.1 X
  simpa using this

theorem aevalBound_9 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a ρ b σ : PadicAlgCl p} {w w' : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (hw' : MvPolynomialCardCondition_27 z η b σ w') (hρ : ρ ≠ 0) (hσ : σ ≠ 0)
    (hr : ‖ρ‖ ≤ ‖σ‖) (hab : ‖a - b‖ ≤ ‖σ‖) (P : (PadicAlgCl p)[X]) :
    w (aeval z P) ≤ w' (aeval z P) := by
  have hσ' : algebraMap (PadicAlgCl p) F σ ≠ 0 := (_root_.map_ne_zero _).2 hσ
  have hLamBound_4 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).2 hρ
  have hx := algebraMapEqOne_51 hw
  have hy : w ((z - algebraMap _ F b) / algebraMap _ F σ) ≤ 1 := by
    have e : z - algebraMap _ F b = algebraMap _ F ρ * ((z - algebraMap _ F a) /
        algebraMap _ F ρ) + algebraMap _ F (a - b) := by
      rw [map_sub]; field_simp; ring
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hσ')), e]
    apply Valuation.map_add_le
    · rw [map_mul, hx, mul_one]
      exact algebraMapBound_48 hw.1 hw.2.1 hr
    · exact algebraMapBound_48 hw.1 hw.2.1 hab
  have ez : aeval ((z - algebraMap _ F b) / algebraMap _ F σ) (P.comp (C b + C σ * X)) =
      aeval z P := by
    rw [aeval_comp]
    congr 1
    simp only [map_add, aeval_C, map_mul, aeval_X]
    field_simp
    rw [add_sub_cancel]
  rw [← ez, hw'.2.2.1]
  exact le_trans (aevalLeSupport_7 hy _) (le_of_eq (Finset.sup_congr rfl fun n _ =>
    algebraMapIdentity_597 hw.1 hw.2.1 hw'.1 hw'.2.1 _))

theorem aevalIdentity_691 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a ρ b σ : PadicAlgCl p} {w w' : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (hw' : MvPolynomialCardCondition_27 z η b σ w') (hρ : ρ ≠ 0) (hσ : σ ≠ 0)
    (hr : ‖ρ‖ = ‖σ‖) (hab : ‖a - b‖ ≤ ‖ρ‖) (P : (PadicAlgCl p)[X]) :
    w (aeval z P) = w' (aeval z P) :=
  le_antisymm (aevalBound_9 hw hw' hρ hσ hr.le (hab.trans hr.le) P)
    (aevalBound_9 hw' hw hσ hρ hr.ge (by rw [norm_sub_rev]; exact hab) P)

theorem algebraMapStrictBound_9 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c a ρ : PadicAlgCl p} {v : Valuation F Γ}
    (hvImpl : MvPolynomialCardCondition_27 z η a ρ v) (ha : IntegralIdentityLogCondition c a ρ) :
    v z < 1 ∧ v (algebraMap _ F c / z) < 1 := by
  obtain ⟨hinImpl, kInProof, algebraMapInProof_148, hc⟩ := ha
  have hLamBound_4 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).2 kInProof
  have ez : z = algebraMap _ F a + algebraMap _ F ρ *
      ((z - algebraMap _ F a) / algebraMap _ F ρ) := by
    field_simp
    ring_nf
  have hG := hvImpl.2.2.1 (C a + C ρ * X)
  simp only [map_add, aeval_C, map_mul, aeval_X] at hG
  rw [← ez] at hG
  have hAlgebraMapEqBy_75 : v (algebraMap _ F ρ) ≤ v z := by
    rw [hG]
    exact Finset.le_sup_of_le (b := 1) (by simp [Polynomial.mem_support_iff, kInProof]) (by simp)
  have hle_a : v (algebraMap _ F a) ≤ v z := by
    by_cases h0 : a = 0
    · simp [h0]
    rw [hG]
    exact Finset.le_sup_of_le (b := 0) (by simp [Polynomial.mem_support_iff, h0]) (by simp)
  have ha1Impl : ‖a‖ < 1 := by
    rcases hinImpl with h | rfl
    · exact h.1
    · simp
  have hz : v z < 1 := by
    rw [ez]
    apply lt_of_le_of_lt (Valuation.map_add _ _ _)
    rw [max_lt_iff, map_mul, algebraMapEqOne_51 hvImpl, mul_one]
    constructor
    · have := algebraMapStrictBound_13 hvImpl.1 hvImpl.2.1 (s := a) (t := 1) (by simpa using ha1Impl)
      simpa using this
    · have := algebraMapStrictBound_13 hvImpl.1 hvImpl.2.1 (s := ρ) (t := 1) (by simpa using algebraMapInProof_148)
      simpa using this
  refine ⟨hz, ?_⟩
  have hcz : v (algebraMap _ F c) < v z := by
    rcases lt_max_iff.1 hc with h | h
    · exact lt_of_lt_of_le (algebraMapStrictBound_13 hvImpl.1 hvImpl.2.1 h) hle_a
    · exact lt_of_lt_of_le (algebraMapStrictBound_13 hvImpl.1 hvImpl.2.1 h) hAlgebraMapEqBy_75
  rw [Valuation.map_div, div_lt_one₀ (lt_of_le_of_lt zero_le hcz)]
  exact hcz

theorem mvPolynomialEqSupport_43 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (s t y : F) :
    MvPolynomial.aeval ![s, t, y] Φ = ∑ m ∈ Φ.support,
      algebraMap _ F (Φ.coeff m) * (s ^ m 0 * t ^ m 1 * y ^ m 2) := by
  conv_lhs => rw [Φ.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_three]
  simp

theorem powLeOne_15 {x l : Γ} (hx : x ≤ l) (hl : l ≤ 1) (n : ℕ) : x ^ n ≤ 1 :=
  pow_le_one' (hx.trans hl) n

theorem powLeL_2 {x y l : Γ} (hx : x ≤ l) (hy : y ≤ l) (hl : l ≤ 1) {a b : ℕ}
    (h : a ≠ 0 ∨ b ≠ 0) : x ^ a * y ^ b ≤ l := by
  rcases h with h | h
  · calc x ^ a * y ^ b ≤ l * 1 :=
          mul_le_mul' ((pow_le_of_le_one zero_le (hx.trans hl) h).trans hx)
            (powLeOne_15 hy hl b)
      _ = l := mul_one l
  · calc x ^ a * y ^ b ≤ 1 * l :=
          mul_le_mul' (powLeOne_15 hx hl a) ((pow_le_of_le_one zero_le (hy.trans hl) h).trans hy)
      _ = l := one_mul l

theorem mvPolynomialLeL_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} {l : Γ} (hl : l ≤ 1)
    {s t y : F} (hs : v s ≤ l) (ht : v t ≤ l) (hy : v y ≤ l)
    (hint : ∀ m, v (algebraMap _ F (Φ.coeff m)) ≤ 1)
    (h0 : v (algebraMap _ F (Φ.coeff 0)) ≤ l) : v (MvPolynomial.aeval ![s, t, y] Φ) ≤ l := by
  rw [mvPolynomialEqSupport_43]
  apply Valuation.map_sum_le
  intro m _
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
  by_cases hm : m = 0
  · subst hm
    simpa using h0
  have h3 : (m 0 ≠ 0 ∨ m 1 ≠ 0) ∨ m 2 ≠ 0 := by
    by_contra hc
    simp only [not_or, ne_eq, not_not] at hc
    apply hm
    ext i
    fin_cases i <;> simp [hc.1.1, hc.1.2, hc.2]
  calc v (algebraMap _ F (Φ.coeff m)) * (v s ^ m 0 * v t ^ m 1 * v y ^ m 2)
      ≤ 1 * l := by
        apply mul_le_mul' (hint m)
        rcases h3 with h3 | h3
        · calc v s ^ m 0 * v t ^ m 1 * v y ^ m 2 ≤ l * 1 :=
                mul_le_mul' (powLeL_2 hs ht hl h3) (powLeOne_15 hy hl _)
            _ = l := mul_one l
        · calc v s ^ m 0 * v t ^ m 1 * v y ^ m 2 ≤ 1 * l :=
                mul_le_mul' (mul_le_one' (powLeOne_15 hs hl _) (powLeOne_15 ht hl _))
                  ((pow_le_of_le_one zero_le (hy.trans hl) h3).trans hy)
            _ = l := one_mul l
    _ = l := one_mul l

theorem rangeBound_77 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    {v : Valuation F Γ} {l : Γ} (hl : l ≤ 1) {x y : F} (hx : v x ≤ l) (hy : v y ≤ l) (k : ℕ) :
    v (∑ i ∈ Finset.range k, y ^ i * x ^ (k - 1 - i)) ≤ 1 ∧
      (2 ≤ k → v (∑ i ∈ Finset.range k, y ^ i * x ^ (k - 1 - i)) ≤ l) := by
  constructor
  · apply Valuation.map_sum_le
    intro i _
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (powLeOne_15 hy hl _) (powLeOne_15 hx hl _)
  · intro hk
    apply Valuation.map_sum_le
    intro i hi
    rw [map_mul, map_pow, map_pow]
    apply powLeL_2 hy hx hl
    rw [Finset.mem_range] at hi
    omega

theorem mvPolynomialLeMul_15 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} {l : Γ} (hl : l ≤ 1)
    {s t x y : F} (hs : v s ≤ l) (ht : v t ≤ l) (hx : v x ≤ l) (hy : v y ≤ l)
    (hint : ∀ m, v (algebraMap _ F (Φ.coeff m)) ≤ 1)
    (h1 : v (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ l) :
    v (MvPolynomial.aeval ![s, t, y] Φ - MvPolynomial.aeval ![s, t, x] Φ) ≤ l * v (y - x) := by
  rw [mvPolynomialEqSupport_43, mvPolynomialEqSupport_43, ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro m _
  have e : algebraMap _ F (Φ.coeff m) * (s ^ m 0 * t ^ m 1 * y ^ m 2) -
      algebraMap _ F (Φ.coeff m) * (s ^ m 0 * t ^ m 1 * x ^ m 2) =
      algebraMap _ F (Φ.coeff m) * (s ^ m 0 * t ^ m 1) *
        (∑ i ∈ Finset.range (m 2), y ^ i * x ^ (m 2 - 1 - i)) * (y - x) := by
    rw [mul_assoc _ _ (y - x), Commute.geom_sum₂_mul (Commute.all _ _)]
    ring
  rw [e, map_mul (v) _ (y - x)]
  refine mul_le_mul' ?_ le_rfl
  have hst : v (s ^ m 0 * t ^ m 1) ≤ 1 := by
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (powLeOne_15 hs hl _) (powLeOne_15 ht hl _)
  obtain ⟨g1, g2⟩ := rangeBound_77 (p := p) hl hx hy (m 2)
  rw [map_mul, map_mul]
  by_cases hk0Impl : m 2 = 0
  · simp [hk0Impl]
  by_cases hk1Impl : m 2 = 1
  · have hG : (∑ i ∈ Finset.range (m 2), y ^ i * x ^ (m 2 - 1 - i)) = 1 := by simp [hk1Impl]
    rw [hG, Valuation.map_one, mul_one]
    by_cases hab : m 0 = 0 ∧ m 1 = 0
    · have hm : m = Finsupp.single 2 1 := by
        ext i
        fin_cases i <;> simp [hab.1, hab.2, hk1Impl]
      rw [hm] at hst ⊢
      exact (mul_le_mul' h1 hst).trans (le_of_eq (mul_one l))
    · have h2 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by tauto
      have := powLeL_2 hs ht hl h2
      rw [map_mul, map_pow, map_pow]
      exact (mul_le_mul' (hint m) this).trans (le_of_eq (one_mul l))
  · have := g2 (by omega)
    calc _ ≤ 1 * 1 * l := mul_le_mul' (mul_le_mul' (hint m) hst) this
      _ = l := by rw [one_mul, one_mul]

theorem mvPolynomialBound_60 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} {l : Γ} (hl : l ≤ 1)
    {s t η : F} (oneLeExpExp : η = MvPolynomial.aeval ![s, t, η] Φ) (hs : v s ≤ l) (ht : v t ≤ l)
    (hη : v η ≤ l) (hint : ∀ m, v (algebraMap _ F (Φ.coeff m)) ≤ 1)
    (h0 : v (algebraMap _ F (Φ.coeff 0)) ≤ l)
    (h1 : v (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ l) (N : ℕ) :
    v ((fun y => MvPolynomial.aeval ![s, t, y] Φ)^[N] 0) ≤ l ∧
      v (η - (fun y => MvPolynomial.aeval ![s, t, y] Φ)^[N] 0) ≤ l ^ N := by
  induction N with
  | zero =>
    simp only [Function.iterate_zero, id, map_zero, sub_zero, pow_zero]
    exact ⟨zero_le, hη.trans hl⟩
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨mvPolynomialLeL_2 hl hs ht ih.1 hint h0, ?_⟩
    have := mvPolynomialLeMul_15 hl hs ht ih.1 hη hint h1
    rw [← oneLeExpExp] at this
    calc _ ≤ l * v (η - (fun y => MvPolynomial.aeval ![s, t, y] Φ)^[N] 0) := this
      _ ≤ l * l ^ N := mul_le_mul' le_rfl ih.2
      _ = l ^ (N + 1) := (pow_succ' l N).symm

theorem mvPolynomialMemA_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (A : IntermediateField (PadicAlgCl p) F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) {s t : F}
    (hs : s ∈ A) (ht : t ∈ A) (N : ℕ) :
    (fun y => MvPolynomial.aeval ![s, t, y] Φ)^[N] 0 ∈ A := by
  induction N with
  | zero => exact zero_mem A
  | succ N ih =>
    rw [Function.iterate_succ_apply', mvPolynomialEqSupport_43]
    exact sum_mem fun m _ => mul_mem (IntermediateField.algebraMap_mem A _)
      (mul_mem (mul_mem (pow_mem hs _) (pow_mem ht _)) (pow_mem ih _))

theorem primrecSuccEqZero_15 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem primrecSuccEqMvPolynomial {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {a ρ : PadicAlgCl p} (ha : IntegralIdentityLogCondition c a ρ) {v : Valuation F Γ}
    (hvImpl : MvPolynomialCardCondition_27 z η a ρ v) :
    ∃ l : Γ, l < 1 ∧ primrecSucc l = 0 ∧ ∀ N, v (η -
      (fun y => MvPolynomial.aeval ![z, algebraMap _ F c / z, y] Φ)^[N] 0) ≤ l ^ N := by
  obtain ⟨hz, hcz⟩ := algebraMapStrictBound_9 hvImpl ha
  have h0 : v (algebraMap _ F (Φ.coeff 0)) < 1 := by
    have := algebraMapStrictBound_13 hvImpl.1 hvImpl.2.1 (s := Φ.coeff 0) (t := 1) (by simpa using hE.zero)
    simpa using this
  have h1 : v (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) < 1 := by
    have := algebraMapStrictBound_13 hvImpl.1 hvImpl.2.1 (s := Φ.coeff (Finsupp.single 2 1)) (t := 1)
      (by simpa using hE.one)
    simpa using this
  have hint : ∀ m, v (algebraMap _ F (Φ.coeff m)) ≤ 1 := fun m => by
    have := algebraMapBound_48 hvImpl.1 hvImpl.2.1 (s := Φ.coeff m) (t := 1) (by simpa using hE.int m)
    simpa using this
  refine ⟨max (max (v z) (v (algebraMap _ F c / z))) (max (v η)
    (max (v (algebraMap _ F (Φ.coeff 0))) (v (algebraMap _ F (Φ.coeff (Finsupp.single 2 1)))))),
    max_lt (max_lt hz hcz) (max_lt hvImpl.2.2.2 (max_lt h0 h1)),
    primrecSuccEqZero_15 (primrecSuccEqZero_15 (hvImpl.1 _) (hvImpl.1 _))
      (primrecSuccEqZero_15 (hvImpl.1 _) (primrecSuccEqZero_15 (hvImpl.1 _) (hvImpl.1 _))), fun N => ?_⟩
  have hl := (max_lt (max_lt hz hcz) (max_lt hvImpl.2.2.2 (max_lt h0 h1))).le
  exact (mvPolynomialBound_60 hl hE.root
    (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
    (le_max_of_le_right (le_max_left _ _)) hint
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) N).2

theorem subLtMul {F : Type} [Field F] (v : Valuation F Γ) (g1 g2 : F) {ε : Γ}
    (hε : ε ≠ 0) : ∃ δ : Γ, δ ≠ 0 ∧ ∀ h1 h2 : F, v (g1 - h1) < δ → v (g2 - h2) < δ →
      v (g1 * g2 - h1 * h2) < ε := by
  have hM1 : (1 : Γ) ≤ max 1 (max (v g1) (v g2)) := le_max_left _ _
  have hM : max 1 (max (v g1) (v g2)) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hM1)
  have key : ∀ d, d < ε * (max 1 (max (v g1) (v g2)))⁻¹ →
      max 1 (max (v g1) (v g2)) * d < ε := by
    intro d hd
    calc max 1 (max (v g1) (v g2)) * d
        < max 1 (max (v g1) (v g2)) * (ε * (max 1 (max (v g1) (v g2)))⁻¹) :=
          mul_lt_mul_of_pos_left hd (zero_lt_iff.2 hM)
      _ = ε := by rw [mul_comm ε, ← mul_assoc, mul_inv_cancel₀ hM, one_mul]
  refine ⟨min 1 (ε * (max 1 (max (v g1) (v g2)))⁻¹), ?_, ?_⟩
  · rcases min_choice 1 (ε * (max 1 (max (v g1) (v g2)))⁻¹) with h | h <;> rw [h]
    · exact one_ne_zero
    · exact mul_ne_zero hε (inv_ne_zero hM)
  intro h1 h2 d1 d2
  have e : g1 * g2 - h1 * h2 = g1 * (g2 - h2) + (g1 - h1) * h2 := by ring
  have hh2Impl : v h2 ≤ max 1 (max (v g1) (v g2)) := by
    have : h2 = g2 - (g2 - h2) := by ring
    rw [this]
    apply Valuation.map_sub_le
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
    · exact le_trans (le_of_lt (lt_of_lt_of_le d2 (min_le_left _ _))) hM1
  rw [e]
  apply Valuation.map_add_lt
  · rw [map_mul]
    calc v g1 * v (g2 - h2) ≤ max 1 (max (v g1) (v g2)) * v (g2 - h2) :=
          mul_le_mul' (le_trans (le_max_left _ _) (le_max_right _ _)) le_rfl
      _ < ε := key _ (lt_of_lt_of_le d2 (min_le_right _ _))
  · rw [map_mul, mul_comm]
    calc v h2 * v (g1 - h1) ≤ max 1 (max (v g1) (v g2)) * v (g1 - h1) :=
          mul_le_mul' hh2Impl le_rfl
      _ < ε := key _ (lt_of_lt_of_le d1 (min_le_right _ _))

theorem hNeSub {F : Type} [Field F] (v : Valuation F Γ) {g : F} (hg : g ≠ 0) {ε : Γ}
    (hε : ε ≠ 0) : ∃ δ : Γ, δ ≠ 0 ∧ ∀ h : F, v (g - h) < δ → h ≠ 0 ∧ v (g⁻¹ - h⁻¹) < ε := by
  have hm : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  refine ⟨min (v g) (ε * (v g * v g)), ?_, ?_⟩
  · rcases min_choice (v g) (ε * (v g * v g)) with h | h <;> rw [h]
    · exact hm
    · exact mul_ne_zero hε (mul_ne_zero hm hm)
  intro h d
  have hDegIdentity_2 : v h = v g := by
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap]
    exact lt_of_lt_of_le d (min_le_left _ _)
  have hh : h ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hDegIdentity_2
    exact hm hDegIdentity_2.symm
  refine ⟨hh, ?_⟩
  rw [inv_sub_inv hg hh, div_eq_mul_inv, map_mul, map_inv₀, map_mul, hDegIdentity_2,
    Valuation.map_sub_swap]
  exact mul_inv_lt_of_lt_mul₀ (lt_of_lt_of_le d (min_le_right _ _))

theorem subDistinct_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (A : IntermediateField (PadicAlgCl p) F) (w w' : Valuation F Γ) (T : Set F)
    (hT : ∀ g ∈ T, ∀ ε : Γ, ε ≠ 0 → ∃ h ∈ A, w (g - h) < ε ∧ w' (g - h) < ε) :
    ∀ g ∈ IntermediateField.adjoin (PadicAlgCl p) T, ∀ ε : Γ, ε ≠ 0 →
      ∃ h ∈ A, w (g - h) < ε ∧ w' (g - h) < ε := by
  have hzeroImpl : ∀ ε : Γ, ε ≠ 0 → ∃ h ∈ A, w ((0 : F) - h) < ε ∧ w' ((0 : F) - h) < ε :=
    fun ε hε => ⟨0, zero_mem A, by simp [zero_lt_iff.2 hε]⟩
  have hminImpl : ∀ naturalInProof_38 derivationInProof_10 : Γ, naturalInProof_38 ≠ 0 → derivationInProof_10 ≠ 0 → min naturalInProof_38 derivationInProof_10 ≠ 0 := by
    intro naturalInProof_38 derivationInProof_10 h1 h2
    rcases min_choice naturalInProof_38 derivationInProof_10 with h | h <;> rw [h] <;> assumption
  let S : IntermediateField (PadicAlgCl p) F :=
    { carrier := {g | ∀ ε : Γ, ε ≠ 0 → ∃ h ∈ A, w (g - h) < ε ∧ w' (g - h) < ε}
      mul_mem' := by
        intro g1 g2 hg1 hg2 ε hε
        obtain ⟨naturalInProof_38, hδ1, k1Impl⟩ := subLtMul w g1 g2 hε
        obtain ⟨derivationInProof_10, hδ2, k2Impl⟩ := subLtMul w' g1 g2 hε
        obtain ⟨h1, m1, a1, b1Impl⟩ := hg1 _ (hminImpl naturalInProof_38 derivationInProof_10 hδ1 hδ2)
        obtain ⟨h2, prodEqMul, a2, b2Impl⟩ := hg2 _ (hminImpl naturalInProof_38 derivationInProof_10 hδ1 hδ2)
        exact ⟨h1 * h2, mul_mem m1 prodEqMul,
          k1Impl h1 h2 (lt_of_lt_of_le a1 (min_le_left _ _)) (lt_of_lt_of_le a2 (min_le_left _ _)),
          k2Impl h1 h2 (lt_of_lt_of_le b1Impl (min_le_right _ _)) (lt_of_lt_of_le b2Impl (min_le_right _ _))⟩
      one_mem' := by
        intro ε hε
        exact ⟨1, one_mem A, by simp [zero_lt_iff.2 hε]⟩
      add_mem' := by
        intro g1 g2 hg1 hg2 ε hε
        obtain ⟨h1, m1, a1, b1Impl⟩ := hg1 _ hε
        obtain ⟨h2, prodEqMul, a2, b2Impl⟩ := hg2 _ hε
        have e : g1 + g2 - (h1 + h2) = (g1 - h1) + (g2 - h2) := by ring
        exact ⟨h1 + h2, add_mem m1 prodEqMul, by rw [e]; exact Valuation.map_add_lt _ a1 a2,
          by rw [e]; exact Valuation.map_add_lt _ b1Impl b2Impl⟩
      zero_mem' := hzeroImpl
      algebraMap_mem' := by
        intro t ε hε
        exact ⟨algebraMap _ F t, IntermediateField.algebraMap_mem A t,
          by simp [zero_lt_iff.2 hε]⟩
      inv_mem' := by
        intro g hg ε hε
        by_cases h0 : g = 0
        · rw [h0, inv_zero]
          exact hzeroImpl ε hε
        obtain ⟨naturalInProof_38, hδ1, k1Impl⟩ := hNeSub w h0 hε
        obtain ⟨derivationInProof_10, hδ2, k2Impl⟩ := hNeSub w' h0 hε
        obtain ⟨h, m, a, b⟩ := hg _ (hminImpl naturalInProof_38 derivationInProof_10 hδ1 hδ2)
        obtain ⟨hh, a'⟩ := k1Impl h (lt_of_lt_of_le a (min_le_left _ _))
        exact ⟨h⁻¹, inv_mem m, a', (k2Impl h (lt_of_lt_of_le b (min_le_right _ _))).2⟩ }
  intro g hg
  have hle : IntermediateField.adjoin (PadicAlgCl p) T ≤ S :=
    IntermediateField.adjoin_le_iff.2 (fun g hg => hT g hg)
  exact hle hg

theorem wIdentity_52 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {a ρ b σ : PadicAlgCl p} (ha : IntegralIdentityLogCondition c a ρ) (hb : IntegralIdentityLogCondition c b σ)
    (hr : ‖ρ‖ = ‖σ‖) (hab : ‖a - b‖ ≤ ‖ρ‖) {w w' : Valuation F Γ} (hw : MvPolynomialCardCondition_27 z η a ρ w)
    (hw' : MvPolynomialCardCondition_27 z η b σ w') : w = w' := by
  have kInProof : ρ ≠ 0 := ha.2.1
  have algebraMapInProof_146 : σ ≠ 0 := hb.2.1
  have hzAImpl : z ∈ (PadicAlgCl p)⟮z⟯ := IntermediateField.mem_adjoin_simple_self _ z
  have hCNotMemAdjoin : algebraMap (PadicAlgCl p) F c / z ∈ (PadicAlgCl p)⟮z⟯ :=
    div_mem (IntermediateField.algebraMap_mem _ c) hzAImpl
  have hA : ∀ h ∈ (PadicAlgCl p)⟮z⟯, w h = w' h := by
    intro h hh
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ h).1 hh
    rw [map_div₀, map_div₀, aevalIdentity_691 hw hw' kInProof algebraMapInProof_146 hr hab r,
      aevalIdentity_691 hw hw' kInProof algebraMapInProof_146 hr hab s]
  obtain ⟨l1, hl1Impl, hPrimrecSuccIdentity, k1Impl⟩ := primrecSuccEqMvPolynomial hE ha hw
  obtain ⟨l2Impl, hl2Impl, hPrimrecSuccIdentity_2, k2Impl⟩ := primrecSuccEqMvPolynomial hE hb hw'
  have hT : ∀ g ∈ ({z, η} : Set F), ∀ ε : Γ, ε ≠ 0 →
      ∃ h ∈ (PadicAlgCl p)⟮z⟯, w (g - h) < ε ∧ w' (g - h) < ε := by
    intro g hg ε hε
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with hg | hg
    · refine ⟨z, hzAImpl, ?_⟩
      rw [hg, sub_self]
      simp [zero_lt_iff.2 hε]
    · rw [hg]
      obtain ⟨submoduleMatrix, hN1⟩ := powStrictBound_62 hl1Impl hPrimrecSuccIdentity hε
      obtain ⟨N2, hN2⟩ := powStrictBound_62 hl2Impl hPrimrecSuccIdentity_2 hε
      refine ⟨_, mvPolynomialMemA_3 _ Φ hzAImpl hCNotMemAdjoin (max submoduleMatrix N2), ?_, ?_⟩
      · exact lt_of_le_of_lt ((k1Impl _).trans
          (pow_le_pow_right_of_le_one' hl1Impl.le (le_max_left _ _))) hN1
      · exact lt_of_le_of_lt ((k2Impl _).trans
          (pow_le_pow_right_of_le_one' hl2Impl.le (le_max_right _ _))) hN2
  refine Valuation.ext fun g => ?_
  by_cases hg0 : g = 0
  · simp [hg0]
  have hgmem : g ∈ (PadicAlgCl p)⟮z, η⟯ := by
    rw [hE.gen]
    exact IntermediateField.mem_top
  have hm : min (w g) (w' g) ≠ 0 := by
    rcases min_choice (w g) (w' g) with h | h <;> rw [h]
    · exact (Valuation.ne_zero_iff w).2 hg0
    · exact (Valuation.ne_zero_iff w').2 hg0
  obtain ⟨h, submoduleSubfield_5, d1, d2⟩ := subDistinct_3 _ w w' _ hT g hgmem _ hm
  have e1 : w h = w g := Valuation.map_eq_of_sub_lt w
    (by rw [Valuation.map_sub_swap]; exact lt_of_lt_of_le d1 (min_le_left _ _))
  have e2 : w' h = w' g := Valuation.map_eq_of_sub_lt w'
    (by rw [Valuation.map_sub_swap]; exact lt_of_lt_of_le d2 (min_le_right _ _))
  rw [← e1, ← e2, hA h submoduleSubfield_5]

def multiplicativeOfAdd_11 (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem addEqMul_91 (r s : ℝ) : multiplicativeOfAdd_11 (r + s) = multiplicativeOfAdd_11 r * multiplicativeOfAdd_11 s := by
  unfold multiplicativeOfAdd_11
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2

theorem iffUnfoldWithZero_6 (r s : ℝ) : multiplicativeOfAdd_11 r < multiplicativeOfAdd_11 s ↔ r < s := by
  unfold multiplicativeOfAdd_11
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem iffNotLt (r s : ℝ) : multiplicativeOfAdd_11 r ≤ multiplicativeOfAdd_11 s ↔ r ≤ s := by
  rw [← not_lt, iffUnfoldWithZero_6, not_lt]

theorem valueNeZero_563 (r : ℝ) : multiplicativeOfAdd_11 r ≠ 0 := WithZero.coe_ne_zero

theorem oneIdentity_383 : multiplicativeOfAdd_11 0 = 1 := rfl

theorem powEqMul_124 (r : ℝ) (n : ℕ) : multiplicativeOfAdd_11 r ^ n = multiplicativeOfAdd_11 (n * r) := by
  induction n with
  | zero => simp [oneIdentity_383]
  | succ n ih =>
    rw [pow_succ, ih, ← addEqMul_91]
    congr 1
    push_cast
    ring

theorem withZeroNeZeroIffExistsEq (γ : Γ) (h0 : γ ≠ 0) (h : primrecSucc γ = 0) : γ = multiplicativeOfAdd_11 (logLeNatAbs γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold primrecSucc at h
  unfold logLeNatAbs multiplicativeOfAdd_11
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h ⊢
  congr 1
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by omega
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  simp only [toAdd_ofAdd, ofLex_toLex]
  ext
  · rfl
  · exact h2

theorem existsZeroLe (γ : Γ) (h : primrecSucc γ = 0) : ∃ a : ℝ, γ ≤ multiplicativeOfAdd_11 a := by
  by_cases h0 : γ = 0
  · exact ⟨0, by rw [h0]; exact zero_le⟩
  · exact ⟨logLeNatAbs γ, (withZeroNeZeroIffExistsEq γ h0 h).le⟩

theorem mulStrictBound_46 {x y c : Γ} (hc : c ≠ 0) (h : x < y) : x * c < y * c :=
  mul_lt_mul_of_pos_right h (zero_lt_iff.2 hc)

theorem powStrictBound_139 (L : Γ) (hL : L < 1) (subgroupZMod_3 : primrecSucc L = 0) (s : ℝ) :
    ∃ n : ℕ, L ^ (n + 1) < multiplicativeOfAdd_11 s := by
  by_cases h0 : L = 0
  · exact ⟨0, by rw [h0, zero_pow (by norm_num)]; exact zero_lt_iff.2 (valueNeZero_563 s)⟩
  have hL' := withZeroNeZeroIffExistsEq L h0 subgroupZMod_3
  have hneg : logLeNatAbs L < 0 := by
    rw [hL', ← oneIdentity_383, iffUnfoldWithZero_6] at hL
    exact hL
  obtain ⟨n, hn⟩ := exists_nat_gt (s / logLeNatAbs L)
  refine ⟨n, ?_⟩
  rw [hL', powEqMul_124, iffUnfoldWithZero_6]
  have h1 : s = s / logLeNatAbs L * logLeNatAbs L := (div_mul_cancel₀ s hneg.ne).symm
  have h2 : (n : ℝ) * logLeNatAbs L < s / logLeNatAbs L * logLeNatAbs L := mul_lt_mul_of_neg_right hn hneg
  push_cast
  linarith

def intermediateFieldInProof_111 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0) (R : IntermediateField K F) : IntermediateField K F where
  carrier := {g | ∀ s : ℝ, ∃ r ∈ R, w (g - r) < multiplicativeOfAdd_11 s}
  mul_mem' := by
    intro g h hg hh s
    obtain ⟨A1, hA1⟩ := existsZeroLe _ (subgroupZMod_3 g)
    obtain ⟨A2, hA2⟩ := existsZeroLe _ (subgroupZMod_3 h)
    set A := max A1 A2
    have hgA : w g ≤ multiplicativeOfAdd_11 A := hA1.trans ((iffNotLt _ _).2 (le_max_left _ _))
    have submoduleSubfield_5 : w h ≤ multiplicativeOfAdd_11 A := hA2.trans ((iffNotLt _ _).2 (le_max_right _ _))
    obtain ⟨r2, hMinInProof_21, hr2Impl⟩ := hh (min (s - A) A)
    have hSubIdentity_46 : w (h - r2) < multiplicativeOfAdd_11 (s - A) :=
      hr2Impl.trans_le ((iffNotLt _ _).2 (min_le_left _ _))
    have hSubIdentity_15 : w (h - r2) < multiplicativeOfAdd_11 A :=
      hr2Impl.trans_le ((iffNotLt _ _).2 (min_le_right _ _))
    have hByIdentity_336 : w r2 ≤ multiplicativeOfAdd_11 A := by
      have : r2 = h - (h - r2) := by ring
      rw [this]
      exact (Valuation.map_sub _ _ _).trans (max_le submoduleSubfield_5 hSubIdentity_15.le)
    obtain ⟨r1, hPadicAlgCl_31, hr1⟩ := hg (s - A)
    refine ⟨r1 * r2, mul_mem hPadicAlgCl_31 hMinInProof_21, ?_⟩
    have e : g * h - r1 * r2 = g * (h - r2) + r2 * (g - r1) := by ring
    have hs : multiplicativeOfAdd_11 A * multiplicativeOfAdd_11 (s - A) = multiplicativeOfAdd_11 s := by
      rw [← addEqMul_91]; congr 1; ring
    rw [e]
    apply Valuation.map_add_lt
    · rw [map_mul]
      calc w g * w (h - r2) ≤ multiplicativeOfAdd_11 A * w (h - r2) := mul_le_mul' hgA le_rfl
        _ = w (h - r2) * multiplicativeOfAdd_11 A := mul_comm _ _
        _ < multiplicativeOfAdd_11 (s - A) * multiplicativeOfAdd_11 A := mulStrictBound_46 (valueNeZero_563 _) hSubIdentity_46
        _ = multiplicativeOfAdd_11 s := by rw [mul_comm, hs]
    · rw [map_mul]
      calc w r2 * w (g - r1) ≤ multiplicativeOfAdd_11 A * w (g - r1) := mul_le_mul' hByIdentity_336 le_rfl
        _ = w (g - r1) * multiplicativeOfAdd_11 A := mul_comm _ _
        _ < multiplicativeOfAdd_11 (s - A) * multiplicativeOfAdd_11 A := mulStrictBound_46 (valueNeZero_563 _) hr1
        _ = multiplicativeOfAdd_11 s := by rw [mul_comm, hs]
  one_mem' := fun s => ⟨1, one_mem _, by
    rw [sub_self, map_zero]; exact zero_lt_iff.2 (valueNeZero_563 s)⟩
  add_mem' := by
    intro g h hg hh s
    obtain ⟨r1, hPadicAlgCl_31, hr1⟩ := hg s
    obtain ⟨r2, hMinInProof_21, hr2Impl⟩ := hh s
    refine ⟨r1 + r2, add_mem hPadicAlgCl_31 hMinInProof_21, ?_⟩
    have e : g + h - (r1 + r2) = (g - r1) + (h - r2) := by ring
    rw [e]
    exact Valuation.map_add_lt _ hr1 hr2Impl
  zero_mem' := fun s => ⟨0, zero_mem _, by
    rw [sub_self, map_zero]; exact zero_lt_iff.2 (valueNeZero_563 s)⟩
  algebraMap_mem' := fun t s => ⟨algebraMap K F t, R.algebraMap_mem t, by
    rw [sub_self, map_zero]; exact zero_lt_iff.2 (valueNeZero_563 s)⟩
  inv_mem' := by
    intro g hg s
    by_cases g0Impl : g = 0
    · exact ⟨0, zero_mem _, by
        rw [g0Impl, inv_zero, sub_self, map_zero]; exact zero_lt_iff.2 (valueNeZero_563 s)⟩
    have hw0 : w g ≠ 0 := (Valuation.ne_zero_iff _).2 g0Impl
    set b := logLeNatAbs (w g)
    have hb : w g = multiplicativeOfAdd_11 b := withZeroNeZeroIffExistsEq _ hw0 (subgroupZMod_3 g)
    obtain ⟨r, hrR, hr⟩ := hg (min b (s + b + b))
    have hr1 : w (g - r) < w g := by
      rw [hb]; exact hr.trans_le ((iffNotLt _ _).2 (min_le_left _ _))
    have hr2Impl : w (r - g) < multiplicativeOfAdd_11 (s + b + b) := by
      rw [Valuation.map_sub_swap]
      exact hr.trans_le ((iffNotLt _ _).2 (min_le_right _ _))
    have hrw : w r = w g := Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap]; exact hr1)
    have tendstoGtAtTop : r ≠ 0 := by
      intro h0; rw [h0, map_zero] at hrw; exact hw0 hrw.symm
    refine ⟨r⁻¹, inv_mem hrR, ?_⟩
    have e : g⁻¹ - r⁻¹ = (r - g) * (g⁻¹ * r⁻¹) := by field_simp
    have hinv : (multiplicativeOfAdd_11 b)⁻¹ = multiplicativeOfAdd_11 (-b) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← addEqMul_91, add_neg_cancel, oneIdentity_383]
    have hvImpl : w (g⁻¹ * r⁻¹) = multiplicativeOfAdd_11 (-b - b) := by
      rw [map_mul, map_inv₀, map_inv₀, hrw, hb, hinv, ← addEqMul_91]
      exact congrArg _ (by ring)
    rw [e, map_mul, hvImpl]
    calc w (r - g) * multiplicativeOfAdd_11 (-b - b) < multiplicativeOfAdd_11 (s + b + b) * multiplicativeOfAdd_11 (-b - b) :=
          mulStrictBound_46 (valueNeZero_563 _) hr2Impl
      _ = multiplicativeOfAdd_11 s := by rw [← addEqMul_91]; congr 1; ring

theorem powBoundInProof_1811 {F : Type} [Field F] (w : Valuation F Γ) {L : Γ} (X Y : F)
    (hX : w X ≤ L) (hY : w Y ≤ L) (k : ℕ) : w (X ^ (k + 1) - Y ^ (k + 1)) ≤ w (X - Y) * L ^ k := by
  rw [← (Commute.all X Y).geom_sum₂_mul, map_mul, mul_comm]
  apply mul_le_mul' le_rfl
  apply Valuation.map_sum_le
  intro i hi
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow, map_pow]
  calc w X ^ i * w Y ^ (k + 1 - 1 - i) ≤ L ^ i * L ^ (k + 1 - 1 - i) :=
        mul_le_mul' (pow_le_pow_left' hX i) (pow_le_pow_left' hY _)
    _ = L ^ k := by rw [← pow_add]; congr 1; omega

theorem powLeL_4 {L x : Γ} (hL : L ≤ 1) (hx : x ≤ L) {n : ℕ} (hn : n ≠ 0) : x ^ n ≤ L := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ]
  calc x ^ m * x ≤ 1 * L := mul_le_mul' (pow_le_one' (hx.trans hL) m) hx
    _ = L := one_mul L

theorem powLeMul_49 {F : Type} [Field F] (w : Valuation F Γ) {L : Γ} (hL : L ≤ 1)
    (κ a b X Y : F) (i j k : ℕ) (hκ : w κ ≤ 1) (ha : w a ≤ L) (hb : w b ≤ L) (hX : w X ≤ L)
    (hY : w Y ≤ L) (hc : i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 1 ∨ w κ ≤ L) :
    w (κ * a ^ i * b ^ j * (X ^ k - Y ^ k)) ≤ L * w (X - Y) := by
  cases k with
  | zero => simp
  | succ k =>
    have key : w κ * w a ^ i * w b ^ j * L ^ k ≤ L := by
      have h1 : w a ^ i ≤ 1 := pow_le_one' (ha.trans hL) i
      have h2 : w b ^ j ≤ 1 := pow_le_one' (hb.trans hL) j
      have h3 : L ^ k ≤ 1 := pow_le_one' hL k
      rcases hc with hi | hj | hk | hκ'
      · calc w κ * w a ^ i * w b ^ j * L ^ k ≤ 1 * L * 1 * 1 :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' hκ (powLeL_4 hL ha hi)) h2) h3
          _ = L := by simp
      · calc w κ * w a ^ i * w b ^ j * L ^ k ≤ 1 * 1 * L * 1 :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' hκ h1) (powLeL_4 hL hb hj)) h3
          _ = L := by simp
      · have hk0Impl : k ≠ 0 := by omega
        calc w κ * w a ^ i * w b    ^ j * L ^ k ≤ 1 * 1 * 1 * L :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' hκ h1) h2) (powLeL_4 hL le_rfl hk0Impl)
          _ = L := by simp
      · calc w κ * w a ^ i * w b ^ j * L ^ k ≤ L * 1 * 1 * 1 :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' hκ' h1) h2) h3
          _ = L := by simp
    rw [map_mul, map_mul, map_mul, map_pow, map_pow]
    calc w κ * w a ^ i * w b ^ j * w (X ^ (k + 1) - Y ^ (k + 1))
        ≤ w κ * w a ^ i * w b ^ j * (w (X - Y) * L ^ k) :=
          mul_le_mul' le_rfl (powBoundInProof_1811 w X Y hX hY k)
      _ = (w κ * w a ^ i * w b ^ j * L ^ k) * w (X - Y) := by ac_rfl
      _ ≤ L * w (X - Y) := mul_le_mul' key le_rfl

theorem mvPolynomialLeMul_9 {R F : Type} [CommRing R] [Field F] [Algebra R F] (w : Valuation F Γ)
    {L : Γ} (hL : L ≤ 1) (Φ : MvPolynomial (Fin 3) R)
    (hcoefImpl : ∀ m, w (algebraMap R F (Φ.coeff m)) ≤ 1)
    (h1 : w (algebraMap R F (Φ.coeff (Finsupp.single 2 1))) ≤ L) (z c' X Y : F) (hz : w z ≤ L)
    (hc : w c' ≤ L) (hX : w X ≤ L) (hY : w Y ≤ L) :
    w (MvPolynomial.aeval ![z, c', X] Φ - MvPolynomial.aeval ![z, c', Y] Φ) ≤ L * w (X - Y) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro d _
  have e : algebraMap R F (Φ.coeff d) * (∏ i, ![z, c', X] i ^ d i) -
      algebraMap R F (Φ.coeff d) * (∏ i, ![z, c', Y] i ^ d i) =
      algebraMap R F (Φ.coeff d) * z ^ d 0 * c' ^ d 1 * (X ^ d 2 - Y ^ d 2) := by
    simp [Fin.prod_univ_three]; ring
  rw [e]
  apply powLeMul_49 w hL _ _ _ _ _ _ _ _ (hcoefImpl d) hz hc hX hY
  by_cases h0 : d 0 ≠ 0
  · exact Or.inl h0
  by_cases h1Impl : d 1 ≠ 0
  · exact Or.inr (Or.inl h1Impl)
  by_cases h2 : d 2 ≠ 1
  · exact Or.inr (Or.inr (Or.inl h2))
  push Not at h0 h1Impl h2
  have hd : d = Finsupp.single 2 1 := by
    ext i
    fin_cases i <;> simp [h0, h1Impl, h2]
  exact Or.inr (Or.inr (Or.inr (hd ▸ h1)))

theorem aevalLtAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {a ρ : PadicAlgCl p} (ha : IntegralIdentityLogCondition c a ρ) {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) : ∀ g (t : PadicAlgCl p), t ≠ 0 → ∃ P Q : (PadicAlgCl p)[X],
      w (g - aeval z P / aeval z Q) < w (algebraMap _ F t) := by
  intro g t ht
  obtain ⟨subgroupZMod_3, hnorm, mvPolynomialInProof_1021, hη⟩ := hw
  have hNeInProof : ∀ s : PadicAlgCl p, s ≠ 0 → w (algebraMap _ F s) ≠ 0 := fun s hs =>
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hs)
  have hvalImpl : ∀ s : PadicAlgCl p, s ≠ 0 →
      w (algebraMap _ F s) = multiplicativeOfAdd_11 (Real.log ‖s‖) := by
    intro s hs
    rw [withZeroNeZeroIffExistsEq _ (hNeInProof s hs) (subgroupZMod_3 _), hnorm]
  have hmono : ∀ s u : PadicAlgCl p, ‖s‖ < ‖u‖ →
      w (algebraMap _ F s) < w (algebraMap _ F u) := by
    intro s u h
    have hu : u ≠ 0 := norm_pos_iff.mp ((norm_nonneg s).trans_lt h)
    by_cases hs : s = 0
    · rw [hs, map_zero, map_zero]; exact zero_lt_iff.2 (hNeInProof u hu)
    rw [hvalImpl s hs, hvalImpl u hu, iffUnfoldWithZero_6]
    exact Real.log_lt_log (norm_pos_iff.mpr hs) h
  have hle1 : ∀ s : PadicAlgCl p, ‖s‖ ≤ 1 → w (algebraMap _ F s) ≤ 1 := by
    intro s h
    by_cases hs : s = 0
    · rw [hs, map_zero, map_zero]; exact zero_le
    rw [hvalImpl s hs, ← oneIdentity_383, iffNotLt]
    exact Real.log_nonpos (norm_nonneg _) h
  have hlt1 : ∀ s : PadicAlgCl p, ‖s‖ < 1 → w (algebraMap _ F s) < 1 := by
    intro s h
    have := hmono s 1 (by rwa [norm_one])
    rwa [map_one, map_one] at this
  have ha1Impl : ‖a‖ < 1 := by
    rcases ha.1 with h | h
    · exact h.1
    · rw [h, norm_zero]; exact one_pos
  have kInProof : ρ ≠ 0 := ha.2.1
  have hAlgebraMapNeRoot_3 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).2 kInProof
  have hZ1 : w ((z - algebraMap _ F a) / algebraMap _ F ρ) = 1 := by
    have := mvPolynomialInProof_1021 Polynomial.X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_one] at this
    exact this
  have hzeq : z = algebraMap _ F ρ * ((z - algebraMap _ F a) / algebraMap _ F ρ) +
      algebraMap _ F a := by
    field_simp; ring
  have hz1Impl : w z < 1 := by
    rw [hzeq]
    apply Valuation.map_add_lt
    · rw [map_mul, hZ1, mul_one]; exact hlt1 _ ha.2.2.1
    · exact hlt1 _ ha1Impl
  have hzρ : z = z / algebraMap _ F ρ * algebraMap _ F ρ := by field_simp
  have hP := mvPolynomialInProof_1021 (Polynomial.X + Polynomial.C (a / ρ))
  have logHeightLeFinrank : aeval ((z - algebraMap _ F a) / algebraMap _ F ρ)
      (Polynomial.X + Polynomial.C (a / ρ)) = z / algebraMap _ F ρ := by
    rw [map_add, aeval_X, aeval_C, map_div₀]; field_simp; ring
  rw [logHeightLeFinrank] at hP
  have hb1 : 1 ≤ w (z / algebraMap _ F ρ) := by
    have hmem1Impl : 1 ∈ (Polynomial.X + Polynomial.C (a / ρ)).support := by
      rw [Polynomial.mem_support_iff]; simp
    have := Finset.le_sup
      (f := fun n => w (algebraMap _ F ((Polynomial.X + Polynomial.C (a / ρ)).coeff n))) hmem1Impl
    rw [← hP] at this
    simpa using this
  have hAlgebraMapEqBy_68 : w (algebraMap _ F a) ≤ w z := by
    by_cases ha0 : a = 0
    · rw [ha0, map_zero, map_zero]; exact zero_le
    have hmem0 : 0 ∈ (Polynomial.X + Polynomial.C (a / ρ)).support := by
      rw [Polynomial.mem_support_iff]; simp [ha0, kInProof]
    have hb0Impl := Finset.le_sup
      (f := fun n => w (algebraMap _ F ((Polynomial.X + Polynomial.C (a / ρ)).coeff n))) hmem0
    rw [← hP] at hb0Impl
    simp only [coeff_add, coeff_X_zero, coeff_C_zero, zero_add] at hb0Impl
    calc w (algebraMap _ F a) = w (algebraMap _ F (a / ρ)) * w (algebraMap _ F ρ) := by
          rw [← map_mul, ← map_mul, div_mul_cancel₀ _ kInProof]
      _ ≤ w (z / algebraMap _ F ρ) * w (algebraMap _ F ρ) := mul_le_mul' hb0Impl le_rfl
      _ = w z := by rw [← map_mul, ← hzρ]
  have hAlgebraMapEqBy_54 : w (algebraMap _ F ρ) ≤ w z := by
    calc w (algebraMap _ F ρ) = 1 * w (algebraMap _ F ρ) := (one_mul _).symm
      _ ≤ w (z / algebraMap _ F ρ) * w (algebraMap _ F ρ) := mul_le_mul' hb1 le_rfl
      _ = w z := by rw [← map_mul, ← hzρ]
  have hc' : w (algebraMap _ F c / z) < 1 := by
    have hcz : w (algebraMap _ F c) < w z := by
      rcases lt_max_iff.1 ha.2.2.2 with h | h
      · exact (hmono _ _ h).trans_le hAlgebraMapEqBy_68
      · exact (hmono _ _ h).trans_le hAlgebraMapEqBy_54
    have hz0Impl : z ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hcz
      exact (not_lt.2 zero_le) hcz
    by_contra hgeImpl
    have hAlgebraMapEqNotLt : 1 ≤ w (algebraMap _ F c / z) := not_lt.1 hgeImpl
    have : w z ≤ w (algebraMap _ F c) := by
      calc w z = 1 * w z := (one_mul _).symm
        _ ≤ w (algebraMap _ F c / z) * w z := mul_le_mul' hAlgebraMapEqNotLt le_rfl
        _ = w (algebraMap _ F c) := by rw [← map_mul, div_mul_cancel₀ _ hz0Impl]
    exact (not_lt.2 this) hcz
  have hmxImpl : ∀ x y : F, ∃ u, max (w x) (w y) = w u := fun x y => by
    rcases max_choice (w x) (w y) with h | h
    exacts [⟨x, h⟩, ⟨y, h⟩]
  obtain ⟨u1, hu1⟩ := hmxImpl z (algebraMap _ F c / z)
  obtain ⟨primrecGtUnpair, hu2⟩ := hmxImpl η (algebraMap _ F (Φ.coeff (Finsupp.single 2 1)))
  obtain ⟨u, hu⟩ := hmxImpl u1 primrecGtUnpair
  set L := max (max (w z) (w (algebraMap _ F c / z)))
    (max (w η) (w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))))) with hLdef
  have hL1Impl : L < 1 := max_lt (max_lt hz1Impl hc') (max_lt hη (hlt1 _ hE.one))
  have hPrimrecSuccEqHLdef : primrecSucc L = 0 := by rw [hLdef, hu1, hu2, hu]; exact subgroupZMod_3 u
  have logDiscr_23 : L ≤ 1 := hL1Impl.le
  have hIntermediateFieldMembership : w z ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have hAlgebraMapLeT : w (algebraMap _ F c / z) ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
  have hLBound_2 : w η ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have lAlgebraMap : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ L :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hcoefImpl : ∀ m, w (algebraMap _ F (Φ.coeff m)) ≤ 1 := fun m => hle1 _ (hE.int m)
  let f : F → F := fun X => MvPolynomial.aeval ![z, algebraMap _ F c / z, X] Φ
  let x : ℕ → F := fun n => f^[n] 0
  have hxs : ∀ n, x (n + 1) = f (x n) := fun n => Function.iterate_succ_apply' f n 0
  have hx0 : x 0 = 0 := rfl
  have oneLeExpExp : f η = η := hE.root.symm
  have hx : ∀ n, w (η - x n) ≤ L ^ (n + 1) := by
    intro n
    induction n with
    | zero => simpa [hx0] using hLBound_2
    | succ n ih =>
      have hxn : w (x n) ≤ L := by
        have e : x n = η - (η - x n) := by ring
        rw [e]
        exact (Valuation.map_sub _ _ _).trans
          (max_le hLBound_2 (ih.trans (powLeL_4 logDiscr_23 le_rfl (Nat.succ_ne_zero n))))
      rw [hxs]
      calc w (η - f (x n)) = w (f η - f (x n)) := by rw [oneLeExpExp]
        _ ≤ L * w (η - x n) :=
          mvPolynomialLeMul_9 w logDiscr_23 Φ hcoefImpl lAlgebraMap z _ η (x n) hIntermediateFieldMembership hAlgebraMapLeT hLBound_2 hxn
        _ ≤ L * L ^ (n + 1) := mul_le_mul' le_rfl ih
        _ = L ^ (n + 1 + 1) := by rw [pow_succ' L (n + 1)]
  have hxR : ∀ n, x n ∈ (PadicAlgCl p)⟮z⟯ := by
    intro n
    induction n with
    | zero => rw [hx0]; exact zero_mem _
    | succ n ih =>
      rw [hxs]
      have hsub : Algebra.adjoin (PadicAlgCl p) (Set.range ![z, algebraMap _ F c / z, x n]) ≤
          ((PadicAlgCl p)⟮z⟯).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact mem_adjoin_simple_self _ z
        · show _ ∈ (PadicAlgCl p)⟮z⟯
          exact div_mem (IntermediateField.algebraMap_mem _ c) (mem_adjoin_simple_self _ z)
        · exact ih
      exact hsub (by rw [← MvPolynomial.aeval_range]; exact ⟨Φ, rfl⟩)
  have hclImpl : (PadicAlgCl p)⟮z, η⟯ ≤ intermediateFieldInProof_111 w subgroupZMod_3 (PadicAlgCl p)⟮z⟯ := by
    rw [adjoin_le_iff]
    intro y hy
    rcases hy with rfl | hy
    · show ∀ s : ℝ, ∃ r ∈ (PadicAlgCl p)⟮y⟯, w (y - r) < multiplicativeOfAdd_11 s
      intro s
      exact ⟨y, mem_adjoin_simple_self _ y, by
        rw [sub_self, map_zero]; exact zero_lt_iff.2 (valueNeZero_563 s)⟩
    · rw [Set.mem_singleton_iff] at hy
      rw [hy]
      show ∀ s : ℝ, ∃ r ∈ (PadicAlgCl p)⟮z⟯, w (η - r) < multiplicativeOfAdd_11 s
      intro s
      obtain ⟨n, hn⟩ := powStrictBound_139 L hL1Impl hPrimrecSuccEqHLdef s
      exact ⟨x n, hxR n, (hx n).trans_lt hn⟩
  have hg : g ∈ intermediateFieldInProof_111 w subgroupZMod_3 (PadicAlgCl p)⟮z⟯ :=
    hclImpl (by rw [hE.gen]; exact IntermediateField.mem_top)
  obtain ⟨r, hrR, hr⟩ := (show ∀ s : ℝ, ∃ r ∈ (PadicAlgCl p)⟮z⟯, w (g - r) < multiplicativeOfAdd_11 s
    from hg) (Real.log ‖t‖)
  obtain ⟨P, Q, hPQ⟩ := (mem_adjoin_simple_iff _ r).1 hrR
  refine ⟨P, Q, ?_⟩
  rw [← hPQ, hvalImpl t ht]
  exact hr

theorem ofLexIdentity_4 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [logLeNatAbs]

theorem primrecSuccEqOfLex_13 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [primrecSucc]

theorem mulEqAdd_156 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, ofLexIdentity_4, ofLexIdentity_4, ofLexIdentity_4]
  rfl

theorem xLtY_10 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) : x < y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [ofLexIdentity_4, ofLexIdentity_4] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl h

theorem xLeY_13 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : primrecSucc x = primrecSucc y)
    (h : logLeNatAbs x ≤ logLeNatAbs y) : x ≤ y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [ofLexIdentity_4, ofLexIdentity_4] at h
  rw [primrecSuccEqOfLex_13, primrecSuccEqOfLex_13, neg_inj] at ho
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, ho.le⟩

theorem valueNeg_6 {x : Γ} (hx : x ≠ 0) (ho : primrecSucc x = 0) (h : x < 1) : logLeNatAbs x < 0 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [ofLexIdentity_4]
  rw [primrecSuccEqOfLex_13, neg_eq_zero] at ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨_, h⟩
  · simpa using h
  · simp [ho] at h

theorem valueEqZero_1452 : logLeNatAbs (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, ofLexIdentity_4]; rfl

theorem powEqMul_117 {x : Γ} (hx : x ≠ 0) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  induction n with
  | zero => simp [valueEqZero_1452]
  | succ n ih => rw [pow_succ, mulEqAdd_156 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem lamStrictBound_2 {lam : Γ} (hAlgebraMapNeZero : lam ≠ 0) (hl : logLeNatAbs lam < 0) (M : Γ) {γ : Γ} (hγ : γ ≠ 0) :
    ∃ N : ℕ, lam ^ N * M < γ := by
  by_cases hM : M = 0
  · exact ⟨0, by rw [hM, mul_zero]; exact zero_lt_iff.mpr hγ⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((logLeNatAbs γ - logLeNatAbs M) / logLeNatAbs lam)
  refine ⟨N, xLtY_10 (mul_ne_zero (pow_ne_zero _ hAlgebraMapNeZero) hM) hγ ?_⟩
  rw [mulEqAdd_156 (pow_ne_zero _ hAlgebraMapNeZero) hM, powEqMul_117 hAlgebraMapNeZero]
  have := (div_lt_iff_of_neg hl).mp hN
  linarith

theorem algebraMapBound_21 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {w : Valuation F Γ} (h0 : ∀ g, primrecSucc (w g) = 0)
    (h1 : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖) {s t : PadicAlgCl p}
    (h : ‖s‖ ≤ ‖t‖) : w (algebraMap _ F s) ≤ w (algebraMap _ F t) := by
  by_cases hs : s = 0
  · simp [hs]
  have ht : t ≠ 0 := by
    rintro rfl
    exact hs (norm_le_zero_iff.mp (by simpa using h))
  apply xLeY_13 ((Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero _).mpr hs))
    ((Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero _).mpr ht)) (by rw [h0, h0])
  rw [h1, h1]
  exact Real.log_le_log (norm_pos_iff.mpr hs) h

theorem algebraMapStrictBound_15 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {w : Valuation F Γ}
    (h1 : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖) {s t : PadicAlgCl p}
    (h : ‖s‖ < ‖t‖) : w (algebraMap _ F s) < w (algebraMap _ F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    simp at h
    exact absurd h (not_lt.mpr (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero _).mpr ht))
  apply xLtY_10 ((Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero _).mpr hs))
    ((Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero _).mpr ht))
  rw [h1, h1]
  exact Real.log_lt_log (norm_pos_iff.mpr hs) h

theorem oneBound_283 {F : Type} [Field F] (v : Valuation F Γ) (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact (v.map_add _ _).trans (max_le ih v.map_one.le)

theorem aevalBound_18 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ} (hρ : ρ ≠ 0) (hw : MvPolynomialCardCondition_27 z η a ρ w)
    (D : Derivation (PadicAlgCl p) F F) (P : (PadicAlgCl p)[X]) :
    w (D (aeval z P) * algebraMap _ F ρ) ≤ w (aeval z P) * w (D z) := by
  have hLamBound_4 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).mpr hρ
  set T := (z - algebraMap _ F a) / algebraMap _ F ρ with hT
  have hz : aeval T (C ρ * X + C a) = z := by
    simp only [map_add, map_mul, aeval_C, aeval_X, hT]
    field_simp
    ring
  set P' := P.comp (C ρ * X + C a)
  have hP : aeval z P = aeval T P' := by rw [aeval_comp, hz]
  have hbalanced : D T * algebraMap _ F ρ = D z := by
    have e : T = algebraMap _ F ρ⁻¹ * (z - algebraMap _ F a) := by
      rw [hT, map_inv₀, div_eq_inv_mul]
    rw [e, ← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_sub, D.map_algebraMap, sub_zero,
      map_inv₀, mul_comm, ← mul_assoc, mul_inv_cancel₀ hLamBound_4, one_mul]
  rw [hP, D.map_aeval, smul_eq_mul, mul_assoc, hbalanced, map_mul]
  gcongr
  rw [hw.2.2.1, hw.2.2.1]
  apply Finset.sup_le
  intro n _
  rw [coeff_derivative]
  calc w (algebraMap _ F (P'.coeff (n + 1) * (n + 1)))
      = w (algebraMap _ F (P'.coeff (n + 1))) * w ((n + 1 : ℕ) : F) := by
        rw [map_mul, map_mul]; push_cast; rfl
    _ ≤ w (algebraMap _ F (P'.coeff (n + 1))) * 1 := by gcongr; exact oneBound_283 w _
    _ = w (algebraMap _ F (P'.coeff (n + 1))) := mul_one _
    _ ≤ _ := by
        by_cases hc : P'.coeff (n + 1) = 0
        · simp [hc]
        · exact Finset.le_sup (f := fun n => w (algebraMap _ F (P'.coeff n)))
            (mem_support_iff.mpr hc)

theorem mulBoundInProof_453 {K F : Type} [Field K] [Field F] [Algebra K F] {w : Valuation F Γ}
    (D : Derivation K F F) (s : F) (d : Γ) {A B : F}
    (hA : w (D A * s) ≤ w A * d) (hB : w (D B * s) ≤ w B * d) :
    w (D (A / B) * s) ≤ w (A / B) * d := by
  by_cases hB0 : B = 0
  · simp [hB0]
  have hwB : w B ≠ 0 := (Valuation.ne_zero_iff w).mpr hB0
  have e : D (A / B) * s = B⁻¹ ^ 2 * (B * (D A * s) - A * (D B * s)) := by
    rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  have h2 : w (B * (D A * s) - A * (D B * s)) ≤ w B * (w A * d) := by
    refine (w.map_sub _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_mul_right hA _
    · rw [map_mul]
      calc w A * w (D B * s) ≤ w A * (w B * d) := mul_le_mul_right hB _
        _ = w B * (w A * d) := mul_left_comm _ _ _
  rw [e, map_mul, map_pow, map_div₀, map_inv₀]
  calc (w B)⁻¹ ^ 2 * w (B * (D A * s) - A * (D B * s))
      ≤ (w B)⁻¹ ^ 2 * (w B * (w A * d)) := mul_le_mul_right h2 _
    _ = w A / w B * d := by
        rw [pow_two, mul_assoc, ← mul_assoc (w B)⁻¹ (w B), inv_mul_cancel₀ hwB, one_mul,
          div_eq_mul_inv]
        ac_rfl

theorem algebraMapLeMul_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ} (hρ : ρ ≠ 0) (hw : MvPolynomialCardCondition_27 z η a ρ w)
    (D : Derivation (PadicAlgCl p) F F) :
    ∀ r ∈ IntermediateField.adjoin (PadicAlgCl p) {z},
      w (D r * algebraMap _ F ρ) ≤ w r * w (D z) := by
  intro r hr
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ r).mp hr
  exact mulBoundInProof_453 D _ _ (aevalBound_18 hρ hw D P) (aevalBound_18 hρ hw D Q)

theorem algebraMapNeZero_33 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c a ρ : PadicAlgCl p} {w : Valuation F Γ} (ha : IntegralIdentityLogCondition c a ρ)
    (hw : MvPolynomialCardCondition_27 z η a ρ w) :
    w z < 1 ∧ w (algebraMap _ F c / z) < 1 ∧ w z ≠ 0 := by
  obtain ⟨_, h1, hg, -⟩ := hw
  obtain ⟨haI, hρ, algebraMapInProof_148, hc⟩ := ha
  have hLamBound_4 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).mpr hρ
  set T := (z - algebraMap _ F a) / algebraMap _ F ρ with hT
  have hzT : z = algebraMap _ F a + algebraMap _ F ρ * T := by rw [hT]; field_simp; ring
  have coefficientNormInProof : w T = 1 := by simpa [support_X] using hg X
  have ha1Impl : ‖a‖ < 1 := by
    rcases haI with h | h
    · exact h.1
    · rw [h, norm_zero]; exact one_pos
  have w1Impl : ∀ t : PadicAlgCl p, ‖t‖ < 1 → w (algebraMap _ F t) < 1 := fun t ht => by
    simpa using algebraMapStrictBound_15 h1 (t := 1) (by simpa using ht)
  have hzρ : w (algebraMap _ F ρ) ≤ w z := by
    have e : z = algebraMap _ F ρ * aeval T (X + C (a / ρ)) := by
      simp only [map_add, aeval_X, aeval_C, map_div₀]; rw [hT]; field_simp; ring
    rw [e, map_mul]
    apply le_mul_of_one_le_right'
    rw [hg]
    have hm : 1 ∈ (X + C (a / ρ)).support := by rw [Polynomial.mem_support_iff]; simp [coeff_X]
    calc (1 : Γ) = w (algebraMap _ F ((X + C (a / ρ)).coeff 1)) := by simp [coeff_X]
      _ ≤ _ := Finset.le_sup (f := fun n => w (algebraMap _ F ((X + C (a / ρ)).coeff n))) hm
  have hza : w (algebraMap _ F a) ≤ w z := by
    by_cases ha0 : a = 0
    · simp [ha0]
    have ha' : algebraMap (PadicAlgCl p) F a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
    have e : z = algebraMap _ F a * aeval T (C (ρ / a) * X + 1) := by
      simp only [map_add, map_mul, aeval_X, aeval_C, map_div₀, map_one]; rw [hT]; field_simp; ring
    rw [e, map_mul]
    apply le_mul_of_one_le_right'
    rw [hg]
    have hm : 0 ∈ (C (ρ / a) * X + 1).support := by rw [Polynomial.mem_support_iff]; simp
    calc (1 : Γ) = w (algebraMap _ F ((C (ρ / a) * X + 1).coeff 0)) := by simp
      _ ≤ _ := Finset.le_sup (f := fun n => w (algebraMap _ F ((C (ρ / a) * X + 1).coeff n))) hm
  have hz0Impl : w z ≠ 0 := by
    intro h0
    have := hzρ
    rw [h0, le_zero_iff, Valuation.zero_iff] at this
    exact hLamBound_4 this
  refine ⟨?_, ?_, hz0Impl⟩
  · rw [hzT]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt (w1Impl a ha1Impl) ?_)
    rw [map_mul, coefficientNormInProof, mul_one]; exact w1Impl ρ algebraMapInProof_148
  · rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr hz0Impl)]
    rcases le_total ‖a‖ ‖ρ‖ with h | h
    · rw [max_eq_right h] at hc; exact lt_of_lt_of_le (algebraMapStrictBound_15 h1 hc) hzρ
    · rw [max_eq_left h] at hc; exact lt_of_lt_of_le (algebraMapStrictBound_15 h1 hc) hza

theorem powLeLam_12 {F : Type} [Field F] (v : Valuation F Γ) {x y : F} {lam : Γ}
    (hx : v x ≤ lam) (hy : v y ≤ lam) (n : ℕ) :
    v (x ^ n - y ^ n) ≤ v (x - y) * lam ^ (n - 1) := by
  rw [← geom_sum₂_mul, map_mul, mul_comm]
  apply mul_le_mul_right _ _
  apply v.map_sum_le
  intro i hi
  rw [map_mul, map_pow, map_pow]
  have hi' : i ≤ n - 1 := by simp at hi; omega
  calc v x ^ i * v y ^ (n - 1 - i) ≤ lam ^ i * lam ^ (n - 1 - i) :=
        mul_le_mul' (pow_le_pow_left' hx i) (pow_le_pow_left' hy _)
    _ = lam ^ (n - 1) := by rw [← pow_add]; congr 1; omega

theorem powLeLam_14 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (D : Derivation K F F) {α N x y : F} {lam M : Γ} (k : ℕ) (hl : lam ≤ 1)
    (hα : v α ≤ 1) (hValueEqZero_33 : D α = 0) (hN : v N ≤ 1) (hDN : v (D N) ≤ M) (hx : v x ≤ lam)
    (hy : v y ≤ lam) (hDy : v (D y) ≤ M) (h1 : k = 1 → v (α * N) ≤ lam) :
    v (α * N * (x ^ k - y ^ k)) ≤ lam * v (x - y) ∧
    v (D (α * N * (x ^ k - y ^ k))) ≤ max (lam * v (D x - D y)) (v (x - y) * M) := by
  have hD : ∀ W, D (α * N * W) = α * N * D W + α * W * D N := by
    intro W; rw [D.leibniz, D.leibniz, hValueEqZero_33]; simp only [smul_eq_mul]; ring
  have hAddSubgroupIdentity : v (α * N) ≤ 1 := by rw [map_mul]; exact mul_le_one' hα hN
  have finsuppSingle_53 : ∀ X, v (α * N * X) ≤ v X := fun X => by
    rw [map_mul]; exact mul_le_of_le_one_left' hAddSubgroupIdentity
  have hIsUnitIdentity_2 : ∀ X, v (α * X * D N) ≤ v X * M := fun X => by
    rw [map_mul, map_mul]
    exact mul_le_mul' (mul_le_of_le_one_left' hα) hDN
  rcases k with _ | _ | k
  · simp
  · simp only [zero_add, pow_one]
    refine ⟨by rw [map_mul]; exact mul_le_mul_left (h1 rfl) _, ?_⟩
    rw [hD, map_sub D]
    refine (v.map_add _ _).trans (max_le_max ?_ (hIsUnitIdentity_2 _))
    rw [map_mul]; exact mul_le_mul_left (h1 rfl) _
  · have hAlgebraMapNeZero : lam ^ (k + 2 - 1) ≤ lam := pow_le_of_le_one zero_le hl (by omega)
    have hW : v (x ^ (k + 2) - y ^ (k + 2)) ≤ v (x - y) * lam :=
      (powLeLam_12 v hx hy _).trans (mul_le_mul_right hAlgebraMapNeZero _)
    refine ⟨(finsuppSingle_53 _).trans (by rw [mul_comm]; exact hW), ?_⟩
    have hDW : D (x ^ (k + 2) - y ^ (k + 2)) =
        ((k + 2 : ℕ) : F) * (x ^ (k + 1) * (D x - D y) + (x ^ (k + 1) - y ^ (k + 1)) * D y) := by
      rw [map_sub D, D.leibniz_pow, D.leibniz_pow]
      simp only [nsmul_eq_mul, smul_eq_mul]
      rw [show k + 2 - 1 = k + 1 by omega]
      ring
    rw [hD]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · refine (finsuppSingle_53 _).trans ?_
      rw [hDW, map_mul]
      refine (mul_le_of_le_one_left' (oneBound_283 v _)).trans ((v.map_add _ _).trans ?_)
      refine max_le_max ?_ ?_
      · rw [map_mul, map_pow]
        refine mul_le_mul_left ?_ _
        exact (pow_le_pow_left' hx _).trans (pow_le_of_le_one zero_le hl (by omega))
      · rw [map_mul]
        refine mul_le_mul' ?_ hDy
        refine (powLeLam_12 v hx hy _).trans ?_
        exact mul_le_of_le_one_right' (pow_le_one₀ zero_le hl)
    · refine (hIsUnitIdentity_2 _).trans (le_max_of_le_right ?_)
      exact mul_le_mul_left (hW.trans (mul_le_of_le_one_right' hl)) _

theorem powLeM_13 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (D : Derivation K F F) {x : F} {M : Γ} (hx : v x ≤ 1) (hD : v (D x) ≤ M) (n : ℕ) :
    v (D (x ^ n)) ≤ M := by
  rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_mul, map_pow]
  refine (mul_le_of_le_one_left' (oneBound_283 v n)).trans ?_
  exact (mul_le_of_le_one_left' (pow_le_one₀ zero_le hx)).trans hD

theorem mulLeM_9 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (D : Derivation K F F) {x y : F} {M : Γ} (hx : v x ≤ 1) (hy : v y ≤ 1) (hDx : v (D x) ≤ M)
    (hDy : v (D y) ≤ M) : v (D (x * y)) ≤ M := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  refine v.map_add_le ?_ ?_
  · rw [map_mul]; exact (mul_le_of_le_one_left' hx).trans hDy
  · rw [map_mul]; exact (mul_le_of_le_one_left' hy).trans hDx

theorem mvPolynomialLeLam {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ) (h0 : ∀ g, primrecSucc (w g) = 0)
    (h1 : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖)
    (D : Derivation (PadicAlgCl p) F F) {z c' : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) {lam M : Γ} (hl : lam ≤ 1)
    (honeImpl : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ lam)
    (hz : w z ≤ lam) (hc : w c' ≤ lam) (hDz : w (D z) ≤ M) (hDrestrict : w (D c') ≤ M)
    {x y : F} (hx : w x ≤ lam) (hy : w y ≤ lam) (hDy : w (D y) ≤ M) :
    w (MvPolynomial.aeval ![z, c', x] Φ - MvPolynomial.aeval ![z, c', y] Φ) ≤ lam * w (x - y) ∧
    w (D (MvPolynomial.aeval ![z, c', x] Φ) - D (MvPolynomial.aeval ![z, c', y] Φ)) ≤
      max (lam * w (D x - D y)) (w (x - y) * M) := by
  have e : ∀ t : F, MvPolynomial.aeval ![z, c', t] Φ = ∑ m ∈ Φ.support,
      algebraMap _ F (Φ.coeff m) * (z ^ m 0 * c' ^ m 1) * t ^ m 2 := by
    intro t
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have hsplit : ∀ m, algebraMap _ F (Φ.coeff m) * (z ^ m 0 * c' ^ m 1) * x ^ m 2 -
      algebraMap _ F (Φ.coeff m) * (z ^ m 0 * c' ^ m 1) * y ^ m 2 =
      algebraMap _ F (Φ.coeff m) * (z ^ m 0 * c' ^ m 1) * (x ^ m 2 - y ^ m 2) := fun m => by ring
  have hT : ∀ m, _ := fun m => powLeLam_14 w D (α := algebraMap _ F (Φ.coeff m))
      (N := z ^ m 0 * c' ^ m 1) (x := x) (y := y) (lam := lam) (M := M) (m 2) hl
      (by simpa using algebraMapBound_21 h0 h1 (t := 1) (by simpa using hint m))
      (D.map_algebraMap _)
      (by rw [map_mul, map_pow, map_pow]
          exact mul_le_one' (pow_le_one₀ zero_le (hz.trans hl)) (pow_le_one₀ zero_le (hc.trans hl)))
      (mulLeM_9 w D (by rw [map_pow]; exact pow_le_one₀ zero_le (hz.trans hl))
        (by rw [map_pow]; exact pow_le_one₀ zero_le (hc.trans hl))
        (powLeM_13 w D (hz.trans hl) hDz _) (powLeM_13 w D (hc.trans hl) hDrestrict _))
      hx hy hDy (fun hm => ?_)
  · rw [e, e]
    refine ⟨?_, ?_⟩
    · rw [← Finset.sum_sub_distrib]
      refine w.map_sum_le fun m _ => ?_
      rw [hsplit]; exact (hT m).1
    · rw [← map_sub D, ← Finset.sum_sub_distrib, map_sum D]
      refine w.map_sum_le fun m _ => ?_
      rw [hsplit]; exact (hT m).2
  · have hα : w (algebraMap _ F (Φ.coeff m)) ≤ 1 := by
      simpa using algebraMapBound_21 h0 h1 (t := 1) (by simpa using hint m)
    by_cases h00Impl : m 0 = 0 ∧ m 1 = 0
    · have hm' : m = Finsupp.single 2 1 := by
        ext i
        fin_cases i <;> simp [h00Impl.1, h00Impl.2, hm]
      rw [h00Impl.1, h00Impl.2, pow_zero, pow_zero, mul_one, mul_one, hm']
      exact honeImpl
    · rw [map_mul, map_mul, map_pow, map_pow]
      refine mul_le_of_le_one_left' hα |>.trans ?_
      rcases not_and_or.mp h00Impl with h | h
      · exact mul_le_of_le_one_right' (pow_le_one₀ zero_le (hc.trans hl)) |>.trans
          ((pow_le_of_le_one zero_le (hz.trans hl) h).trans hz)
      · exact mul_le_of_le_one_left' (pow_le_one₀ zero_le (hz.trans hl)) |>.trans
          ((pow_le_of_le_one zero_le (hc.trans hl) h).trans hc)

theorem mulStrictBound_27 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (D : Derivation K F F) (L : IntermediateField K F) {h1 h2 : F}
    (a1 : ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (h1 - r) < γ ∧ w (D h1 - D r) < γ)
    (a2 : ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (h2 - r) < γ ∧ w (D h2 - D r) < γ) :
    ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (h1 * h2 - r) < γ ∧ w (D (h1 * h2) - D r) < γ := by
  intro γ hγ
  set W := max (max (max (w h1) (w h2)) (max (w (D h1)) (w (D h2)))) 1 with hW
  have hW1Impl : 1 ≤ W := le_max_right _ _
  have hPolynomialGtAlgebraMap : W ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hW1Impl)
  set g' := min 1 (γ / W) with hg'
  have hg0 : g' ≠ 0 := by
    rw [hg']; rcases min_choice (1 : Γ) (γ / W) with h | h <;> rw [h]
    · exact one_ne_zero
    · exact div_ne_zero hγ hPolynomialGtAlgebraMap
  have hTotalDegreeLeG : W * g' ≤ γ := by
    calc W * g' ≤ W * (γ / W) := mul_le_mul_right (min_le_right _ _) _
      _ = γ := by rw [mul_div_cancel₀ _ hPolynomialGtAlgebraMap]
  have hprodImpl : ∀ x y : F, w x ≤ W → w y < g' → w (x * y) < γ := fun x y hx hy => by
    rw [map_mul]
    exact lt_of_lt_of_le (lt_of_le_of_lt (mul_le_mul_left hx _)
      (mul_lt_mul_of_pos_left hy (zero_lt_iff.mpr hPolynomialGtAlgebraMap))) hTotalDegreeLeG
  have hEquivIdentity_3 : ∀ x y : F, w x < g' → w y ≤ W → w (x * y) < γ := fun x y hx hy => by
    rw [mul_comm]; exact hprodImpl y x hy hx
  have hsub : ∀ x y : F, w x < γ → w y < γ → w (x - y) < γ := fun x y hx hy => by
    rw [sub_eq_add_neg]; exact w.map_add_lt hx (by rwa [w.map_neg])
  have hle : ∀ x : F, w x < g' → w x ≤ W := fun x hx =>
    (hx.le.trans (min_le_left _ _)).trans hW1Impl
  obtain ⟨r1, hr1, e1, f1⟩ := a1 g' hg0
  obtain ⟨r2, hr2Impl, e2, f2⟩ := a2 g' hg0
  have b1Impl : w h1 ≤ W := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have b2Impl : w h2 ≤ W := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have b3Impl : w (D h1) ≤ W := le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have b4Impl : w (D h2) ≤ W := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  refine ⟨r1 * r2, L.mul_mem hr1 hr2Impl, ?_, ?_⟩
  · have e : h1 * h2 - r1 * r2 = h1 * (h2 - r2) + (h1 - r1) * h2 - (h1 - r1) * (h2 - r2) := by ring
    rw [e]
    exact hsub _ _ (w.map_add_lt (hprodImpl _ _ b1Impl e2) (hEquivIdentity_3 _ _ e1 b2Impl)) (hEquivIdentity_3 _ _ e1 (hle _ e2))
  · have e : D (h1 * h2) - D (r1 * r2) = D h1 * (h2 - r2) + h1 * (D h2 - D r2) +
        (D h1 - D r1) * h2 + (h1 - r1) * D h2 - (D h1 - D r1) * (h2 - r2) -
        (h1 - r1) * (D h2 - D r2) := by
      rw [D.leibniz, D.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
    rw [e]
    refine hsub _ _ (hsub _ _ (w.map_add_lt (w.map_add_lt (w.map_add_lt (hprodImpl _ _ b3Impl e2)
      (hprodImpl _ _ b1Impl f2)) (hEquivIdentity_3 _ _ f1 b2Impl)) (hEquivIdentity_3 _ _ e1 b4Impl)) (hEquivIdentity_3 _ _ f1 (hle _ e2)))
      (hEquivIdentity_3 _ _ e1 (hle _ f2))

theorem mulBoundInProof_308 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (D : Derivation K F F) (L : IntermediateField K F) (s : F) (d : Γ)
    (hL : ∀ r ∈ L, w (D r * s) ≤ w r * d) {h : F}
    (decreasingByInProof : ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (h - r) < γ ∧ w (D h - D r) < γ) :
    w (D h * s) ≤ w h * d := by
  by_cases hD : D h = 0
  · simp [hD]
  by_cases hh : h = 0
  · simp [hh]
  have derivationInProof_133 : w h ≠ 0 := (Valuation.ne_zero_iff w).mpr hh
  have hDerivativeEqPos : w (D h) ≠ 0 := (Valuation.ne_zero_iff w).mpr hD
  obtain ⟨r, hr, e, f⟩ := decreasingByInProof (min (w h) (w (D h))) (by
    rcases min_choice (w h) (w (D h)) with h' | h' <;> rw [h'] <;> assumption)
  have erImpl : w r = w h :=
    w.map_eq_of_sub_lt (by rw [w.map_sub_swap]; exact e.trans_le (min_le_left _ _))
  have fr : w (D r) = w (D h) :=
    w.map_eq_of_sub_lt (by rw [w.map_sub_swap]; exact f.trans_le (min_le_right _ _))
  rw [map_mul, ← fr, ← map_mul, ← erImpl]
  exact hL r hr

theorem algebraMapLeMul_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {a ρ : PadicAlgCl p} (ha : IntegralIdentityLogCondition c a ρ) {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (D : Derivation (PadicAlgCl p) F F) :
    ∀ g, w (D g * algebraMap _ F ρ) ≤ w g * w (D z) := by
  intro g
  have hρ : ρ ≠ 0 := ha.2.1
  obtain ⟨hz1Impl, hc1, hz0Impl⟩ := algebraMapNeZero_33 ha hw
  have h0 := hw.1
  have h1 := hw.2.1
  have hη := hw.2.2.2
  set c' := algebraMap (PadicAlgCl p) F c / z with hc'
  set L := IntermediateField.adjoin (PadicAlgCl p) ({z} : Set F) with hL
  have hIntermediateFieldMembership : z ∈ L := IntermediateField.mem_adjoin_simple_self _ _
  have hDivMemIdentity_2 : c' ∈ L := L.div_mem (L.algebraMap_mem c) hIntermediateFieldMembership
  set lam := max (max (w z) (w c'))
    (max (w η) (w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))))) with hlam
  have honeImpl : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) < 1 := by
    simpa using algebraMapStrictBound_15 h1 (t := 1) (by simpa using hE.one)
  have hl1Impl : lam < 1 := max_lt (max_lt hz1Impl hc1) (max_lt hη honeImpl)
  have hzlImpl : w z ≤ lam := le_max_of_le_left (le_max_left _ _)
  have hclImpl : w c' ≤ lam := le_max_of_le_left (le_max_right _ _)
  have hLamEqLeMaxOfLeRight : w η ≤ lam := le_max_of_le_right (le_max_left _ _)
  have differentiableAtGtTop : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ lam :=
    le_max_of_le_right (le_max_right _ _)
  have hAlgebraMapNeZero : lam ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hz0Impl) hzlImpl)
  have hPrimrecSuccIdentity_61 : primrecSucc lam = 0 := by
    rcases max_choice (max (w z) (w c'))
        (max (w η) (w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))))) with h | h <;>
      rw [hlam, h]
    · rcases max_choice (w z) (w c') with h' | h' <;> rw [h'] <;> exact h0 _
    · rcases max_choice (w η) (w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1)))) with h' | h' <;>
        rw [h'] <;> exact h0 _
  have hlg : logLeNatAbs lam < 0 := valueNeg_6 hAlgebraMapNeZero hPrimrecSuccIdentity_61 hl1Impl
  set M := max (max (w (D z)) (w (D c'))) (w (D η)) with hM
  set Ψ : F → F := fun x => MvPolynomial.aeval ![z, c', x] Φ with hΨ
  have oneLeExpExp : Ψ η = η := hE.root.symm
  have hByIdentity_870 : ∀ x ∈ L, Ψ x ∈ L := by
    intro x hx
    have key : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), MvPolynomial.aeval ![z, c', x] P ∈ L :=
      fun P => MvPolynomial.induction_on (motive := fun P => MvPolynomial.aeval ![z, c', x] P ∈ L) P
        (fun a => by rw [MvPolynomial.aeval_C]; exact L.algebraMap_mem a)
        (fun P Q hP hQ => by rw [map_add]; exact L.add_mem hP hQ)
        (fun P i hP => by
          rw [map_mul, MvPolynomial.aeval_X]
          refine L.mul_mem hP ?_
          fin_cases i
          · exact hIntermediateFieldMembership
          · exact hDivMemIdentity_2
          · exact hx)
    exact key Φ
  have hitImpl : ∀ N : ℕ, Ψ^[N] 0 ∈ L ∧ w (Ψ^[N] 0) ≤ lam ∧ w (Ψ^[N] 0 - η) ≤ lam ^ (N + 1) ∧
      w (D (Ψ^[N] 0) - D η) ≤ lam ^ N * M := by
    intro N
    induction N with
    | zero =>
      simp only [Function.iterate_zero, id, zero_add, pow_one, pow_zero, one_mul, zero_sub,
        map_zero, Valuation.map_neg]
      exact ⟨L.zero_mem, zero_le, hLamEqLeMaxOfLeRight, le_max_right _ _⟩
    | succ N ih =>
      obtain ⟨hxL, hx, he, hf⟩ := ih
      have hC := mvPolynomialLeLam w h0 h1 D hE.int hl1Impl.le differentiableAtGtTop hzlImpl hclImpl
        (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _)) hx hLamEqLeMaxOfLeRight
        (le_max_right _ _)
      rw [Function.iterate_succ_apply']
      have e1 : w (Ψ (Ψ^[N] 0) - η) ≤ lam ^ (N + 1 + 1) := by
        calc w (Ψ (Ψ^[N] 0) - η) = w (Ψ (Ψ^[N] 0) - Ψ η) := by rw [oneLeExpExp]
          _ ≤ lam * w (Ψ^[N] 0 - η) := hC.1
          _ ≤ lam * lam ^ (N + 1) := mul_le_mul_right he _
          _ = lam ^ (N + 1 + 1) := by rw [pow_succ' lam (N + 1)]
      refine ⟨hByIdentity_870 _ hxL, ?_, e1, ?_⟩
      · have e2 : Ψ (Ψ^[N] 0) = η + (Ψ (Ψ^[N] 0) - η) := by ring
        rw [e2]
        exact w.map_add_le hLamEqLeMaxOfLeRight (e1.trans (pow_le_of_le_one zero_le hl1Impl.le (by omega)))
      · calc w (D (Ψ (Ψ^[N] 0)) - D η) = w (D (Ψ (Ψ^[N] 0)) - D (Ψ η)) := by rw [oneLeExpExp]
          _ ≤ max (lam * w (D (Ψ^[N] 0) - D η)) (w (Ψ^[N] 0 - η) * M) := hC.2
          _ ≤ lam ^ (N + 1) * M := by
            refine max_le ?_ (mul_le_mul_left he _)
            calc lam * w (D (Ψ^[N] 0) - D η) ≤ lam * (lam ^ N * M) := mul_le_mul_right hf _
              _ = lam ^ (N + 1) * M := by rw [pow_succ', mul_assoc]
  have hPowEqFieldSimp : ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (η - r) < γ ∧ w (D η - D r) < γ := by
    intro γ hγ
    obtain ⟨N, hN⟩ := lamStrictBound_2 hAlgebraMapNeZero hlg (max M 1) hγ
    obtain ⟨hxL, -, he, hf⟩ := hitImpl N
    have hb : lam ^ N ≤ lam ^ N * max M 1 := le_mul_of_one_le_right' (le_max_right _ _)
    refine ⟨_, hxL, ?_, ?_⟩
    · rw [w.map_sub_swap]
      exact lt_of_le_of_lt
        (he.trans ((pow_le_pow_right_of_le_one' hl1Impl.le (Nat.le_succ N)).trans hb)) hN
    · rw [w.map_sub_swap]
      exact lt_of_le_of_lt (hf.trans (mul_le_mul_right (le_max_left _ _) _)) hN
  let S : Subalgebra (PadicAlgCl p) F :=
    { carrier := {h | ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (h - r) < γ ∧ w (D h - D r) < γ}
      mul_mem' := fun {a b} ha hb => mulStrictBound_27 w D L ha hb
      one_mem' := fun γ hγ => ⟨1, L.one_mem, by simpa using zero_lt_iff.mpr hγ,
        by simpa using zero_lt_iff.mpr hγ⟩
      add_mem' := fun {a b} ha hb γ hγ => by
        obtain ⟨r1, hr1, e1, f1⟩ := ha γ hγ
        obtain ⟨r2, hr2Impl, e2, f2⟩ := hb γ hγ
        refine ⟨r1 + r2, L.add_mem hr1 hr2Impl, ?_, ?_⟩
        · rw [show a + b - (r1 + r2) = (a - r1) + (b - r2) by ring]
          exact w.map_add_lt e1 e2
        · rw [map_add D, map_add D,
            show D a + D b - (D r1 + D r2) = (D a - D r1) + (D b - D r2) by ring]
          exact w.map_add_lt f1 f2
      zero_mem' := fun γ hγ => ⟨0, L.zero_mem, by simpa using zero_lt_iff.mpr hγ,
        by simpa using zero_lt_iff.mpr hγ⟩
      algebraMap_mem' := fun t γ hγ => ⟨algebraMap _ F t, L.algebraMap_mem t,
        by simpa using zero_lt_iff.mpr hγ, by simpa using zero_lt_iff.mpr hγ⟩ }
  have hallImpl : ∀ h ∈ Algebra.adjoin (PadicAlgCl p) ({z, η} : Set F),
      w (D h * algebraMap _ F ρ) ≤ w h * w (D z) := by
    intro h hh
    have hS : h ∈ S := Algebra.adjoin_le (S := S) (by
      rintro x (rfl | rfl)
      · exact fun γ hγ => ⟨x, hIntermediateFieldMembership, by simpa using zero_lt_iff.mpr hγ,
          by simpa using zero_lt_iff.mpr hγ⟩
      · exact hPowEqFieldSimp) hh
    exact mulBoundInProof_308 w D L _ _ (algebraMapLeMul_2 hρ hw D) hS
  have hg : g ∈ IntermediateField.adjoin (PadicAlgCl p) ({z, η} : Set F) := by
    rw [hE.gen]; exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hg
  exact mulBoundInProof_453 D _ _ (hallImpl r hr) (hallImpl s hs)

def mvPolynomialAeval_64 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (PadicAlgCl p) R]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (x y : R) : R[X] :=
  X - MvPolynomial.aeval ![C x, C y, X] Φ


theorem sumLtOne_12 {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · exact h j (Finset.mem_insert_self _ _)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem sumLeOne_16 {p : ℕ} [Fact p.Prime] (s : Multiset (PadicAlgCl p))
    (h : ∀ x ∈ s, ‖x‖ ≤ 1) : ‖s.sum‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact h a (Multiset.mem_cons_self _ _)
    · exact ih fun x hx => h x (Multiset.mem_cons_of_mem hx)

theorem mvPolynomialCompAevalApplyEq {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] [CommRing S] [Algebra (PadicAlgCl p) S]
    (f : R →ₐ[PadicAlgCl p] S) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (x y : R) :
    (mvPolynomialAeval_64 Φ x y).map (f : R →+* S) = mvPolynomialAeval_64 Φ (f x) (f y) := by
  have h := MvPolynomial.comp_aeval_apply (f := ![C x, C y, X]) (Polynomial.mapAlgHom f) Φ
  simp only [mvPolynomialAeval_64, Polynomial.map_sub, Polynomial.map_X]
  congr 1
  rw [← Polynomial.coe_mapAlgHom, h]
  refine congrArg (fun g => MvPolynomial.aeval g Φ) ?_
  funext i
  fin_cases i <;> simp

theorem mulLtOne_4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha1Impl : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) (hd1Impl : d ≤ 1)
    (h : a < 1 ∨ b < 1 ∨ c < 1 ∨ d < 1) : a * b * c * d < 1 := by
  have hab : a * b ≤ 1 := by nlinarith
  have habc : a * b * c ≤ 1 := by nlinarith [mul_nonneg ha hb]
  rcases h with h | h | h | h
  · calc a * b * c * d ≤ a * 1 * 1 * 1 := by gcongr
      _ < 1 := by simpa using h
  · calc a * b * c * d ≤ 1 * b * 1 * 1 := by gcongr
      _ < 1 := by simpa using h
  · calc a * b * c * d ≤ 1 * 1 * c * 1 := by gcongr
      _ < 1 := by simpa using h
  · calc a * b * c * d ≤ 1 * d := by gcongr
      _ < 1 := by simpa using h

theorem mulLtOne_23 {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (ha1Impl : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) (hd1Impl : d ≤ 1) (he1 : e ≤ 1)
    (h : a < 1 ∨ b < 1 ∨ c < 1 ∨ d < 1 ∨ e < 1) : a * b * c * d * e < 1 := by
  rcases h with h | h | h | h | h
  · exact (mul_le_of_le_one_right (by positivity) he1).trans_lt
      (mulLtOne_4 ha hb hc hd ha1Impl hb1 hc1 hd1Impl (Or.inl h))
  · exact (mul_le_of_le_one_right (by positivity) he1).trans_lt
      (mulLtOne_4 ha hb hc hd ha1Impl hb1 hc1 hd1Impl (Or.inr (Or.inl h)))
  · exact (mul_le_of_le_one_right (by positivity) he1).trans_lt
      (mulLtOne_4 ha hb hc hd ha1Impl hb1 hc1 hd1Impl (Or.inr (Or.inr (Or.inl h))))
  · exact (mul_le_of_le_one_right (by positivity) he1).trans_lt
      (mulLtOne_4 ha hb hc hd ha1Impl hb1 hc1 hd1Impl (Or.inr (Or.inr (Or.inr h))))
  · have h4 : a * b * c * d ≤ 1 := by nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) hc]
    calc a * b * c * d * e ≤ 1 * e := by gcongr
      _ < 1 := by simpa using h

theorem mvPolynomialEqPow_11 {p : ℕ} [Fact p.Prime] (x y : PadicAlgCl p)
    (m : Fin 3 →₀ ℕ) (c : PadicAlgCl p) :
    MvPolynomial.aeval ![C x, C y, (X : (PadicAlgCl p)[X])] (MvPolynomial.monomial m c) =
      C (c * x ^ m 0 * y ^ m 1) * X ^ m 2 := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_three]
  simp [C_mul, C_pow, mul_assoc]

theorem mvPolynomialStrictBound_2 {p : ℕ} [Fact p.Prime] {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h0 : ‖Φ.coeff 0‖ < 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    {x y t : PadicAlgCl p} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (ht : ‖t‖ < 1) :
    ‖(MvPolynomial.aeval ![C x, C y, (X : (PadicAlgCl p)[X])] Φ).eval t‖ < 1 ∧
      ‖(MvPolynomial.aeval ![C x, C y, (X : (PadicAlgCl p)[X])] Φ).derivative.eval t‖ < 1 := by
  have hΦ := Φ.support_sum_monomial_coeff
  rw [← hΦ, map_sum]
  simp only [mvPolynomialEqPow_11, eval_finsetSum, derivative_sum, derivative_C_mul_X_pow,
    eval_mul, eval_C, eval_pow, eval_X]
  have hxn : ∀ n : ℕ, ‖x ^ n‖ ≤ 1 := fun n => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx.le
  have hynImpl : ∀ n : ℕ, ‖y ^ n‖ ≤ 1 := fun n => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy.le
  have subIff_4 : ∀ n : ℕ, ‖t ^ n‖ ≤ 1 := fun n => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht.le
  have hxs : ∀ n : ℕ, n ≠ 0 → ‖x ^ n‖ < 1 := fun n hn => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx hn
  have hysImpl : ∀ n : ℕ, n ≠ 0 → ‖y ^ n‖ < 1 := fun n hn => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hy hn
  have htsImpl : ∀ n : ℕ, n ≠ 0 → ‖t ^ n‖ < 1 := fun n hn => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht hn
  have hN : ∀ n : ℕ, ‖((n : ℕ) : PadicAlgCl p)‖ ≤ 1 := fun n =>
    IsUltrametricDist.norm_natCast_le_one _ n
  have hm0 : ∀ m : Fin 3 →₀ ℕ, m 0 = 0 → m 1 = 0 → m 2 = 0 → m = 0 := fun m a b c => by
    ext i; fin_cases i <;> simp [a, b, c]
  have hm1 : ∀ m : Fin 3 →₀ ℕ, m 0 = 0 → m 1 = 0 → m 2 = 1 → m = Finsupp.single 2 1 :=
    fun m a b c => by ext i; fin_cases i <;> simp [a, b, c]
  constructor
  · refine sumLtOne_12 _ _ fun m _ => ?_
    rw [norm_mul, norm_mul, norm_mul]
    refine mulLtOne_4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (hint m) (hxn _) (hynImpl _) (subIff_4 _) ?_
    by_cases a0 : m 0 = 0
    · by_cases b0Impl : m 1 = 0
      · by_cases c0 : m 2 = 0
        · left; rw [hm0 m a0 b0Impl c0]; exact h0
        · exact Or.inr (Or.inr (Or.inr (htsImpl _ c0)))
      · exact Or.inr (Or.inr (Or.inl (hysImpl _ b0Impl)))
    · exact Or.inr (Or.inl (hxs _ a0))
  · refine sumLtOne_12 _ _ fun m _ => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    refine mulLtOne_23 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (hint m) (hxn _) (hynImpl _) (hN _) (subIff_4 _) ?_
    by_cases a0 : m 0 = 0
    · by_cases b0Impl : m 1 = 0
      · by_cases c0 : m 2 = 0
        · right; right; right; left; simp [c0]
        · by_cases c1 : m 2 = 1
          · left; rw [hm1 m a0 b0Impl c1]; exact h1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (htsImpl _ (by omega)))))
      · exact Or.inr (Or.inr (Or.inl (hysImpl _ b0Impl)))
    · exact Or.inr (Or.inl (hxs _ a0))

theorem evalEqDerivative_11 {p : ℕ} [Fact p.Prime] {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h0 : ‖Φ.coeff 0‖ < 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    {x y : PadicAlgCl p} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ (mvPolynomialAeval_64 Φ x y).eval t = 0 ∧
      (mvPolynomialAeval_64 Φ x y).derivative.eval t ≠ 0 := by
  set Ψ := MvPolynomial.aeval ![C x, C y, (X : (PadicAlgCl p)[X])] Φ with hΨ
  have hg : mvPolynomialAeval_64 Φ x y = X - Ψ := rfl
  have hderImpl : ∀ t : PadicAlgCl p, ‖t‖ < 1 → (mvPolynomialAeval_64 Φ x y).derivative.eval t ≠ 0 := by
    intro t ht h
    rw [hg, derivative_sub, derivative_X, eval_sub, eval_one, sub_eq_zero] at h
    have := (mvPolynomialStrictBound_2 hint h0 h1 hx hy ht).2
    rw [← h, norm_one] at this
    exact lt_irrefl _ this
  suffices ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ (mvPolynomialAeval_64 Φ x y).eval t = 0 from
    let ⟨t, ht, h⟩ := this; ⟨t, ht, h, hderImpl t ht⟩
  have hz := mvPolynomialStrictBound_2 hint h0 h1 hx hy (t := 0) (by simp)
  by_cases hg0 : (mvPolynomialAeval_64 Φ x y).eval 0 = 0
  · exact ⟨0, by simp, hg0⟩
  by_contra hno
  push Not at hno
  have hs := (IsAlgClosed.splits (mvPolynomialAeval_64 Φ x y)).eval_derivative_eq_eval_mul_sum hg0
  have hsum : ‖((mvPolynomialAeval_64 Φ x y).roots.map fun r => 1 / (0 - r)).sum‖ ≤ 1 := by
    refine sumLeOne_16 _ fun w hw => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hw
    have hr1 : 1 ≤ ‖r‖ := by
      by_contra hlt
      push Not at hlt
      exact hno r hlt (Polynomial.mem_roots'.mp hr).2
    rw [norm_div, norm_one, zero_sub, norm_neg]
    exact div_le_one_of_le₀ hr1 (norm_nonneg _)
  have hvalImpl : ‖(mvPolynomialAeval_64 Φ x y).eval 0‖ < 1 := by
    rw [hg, eval_sub, eval_X, zero_sub, norm_neg]; exact hz.1
  have hd : ‖(mvPolynomialAeval_64 Φ x y).derivative.eval 0‖ < 1 := by
    rw [hs, norm_mul]
    calc _ ≤ ‖(mvPolynomialAeval_64 Φ x y).eval 0‖ * 1 := by gcongr
      _ < 1 := by simpa using hvalImpl
  have h1Impl : (1 : PadicAlgCl p) = (mvPolynomialAeval_64 Φ x y).derivative.eval 0 +
      Ψ.derivative.eval 0 := by
    rw [hg, derivative_sub, derivative_X, eval_sub, eval_one]; ring
  have := IsUltrametricDist.norm_add_le_max ((mvPolynomialAeval_64 Φ x y).derivative.eval 0)
    (Ψ.derivative.eval 0)
  rw [← h1Impl, norm_one] at this
  exact absurd this (not_le.mpr (max_lt hd hz.2))



def powerSeries_44 {K : Type} [Field K] (G : (PowerSeries K)[X]) (x e : PowerSeries K) :
    ℕ → PowerSeries K
  | 0 => 0
  | n + 1 => powerSeries_44 G x e n - e * G.eval (x + powerSeries_44 G x e n)

theorem powerSeriesDvdEval {K : Type} [Field K] (G : (PowerSeries K)[X]) (x e y : PowerSeries K)
    (he : e * G.derivative.eval x = 1) (hy : PowerSeries.X ∣ y) (n : ℕ)
    (hq : PowerSeries.X ^ (n + 1) ∣ G.eval (x + y)) :
    PowerSeries.X ^ (n + 2) ∣ G.eval (x + (y - e * G.eval (x + y))) := by
  obtain ⟨k, hk⟩ := binomExpansion G (x + y) (-(e * G.eval (x + y)))
  have h1 : x + (y - e * G.eval (x + y)) = x + y + -(e * G.eval (x + y)) := by ring
  rw [h1, hk]
  have h2 : G.eval (x + y) + G.derivative.eval (x + y) * -(e * G.eval (x + y)) +
      k * (-(e * G.eval (x + y))) ^ 2 =
      e * (G.eval (x + y) * (G.derivative.eval x - G.derivative.eval (x + y))) +
      k * (-(e * G.eval (x + y))) ^ 2 := by
    linear_combination (-(G.eval (x + y))) * he
  rw [h2]
  have hd : PowerSeries.X ∣ G.derivative.eval x - G.derivative.eval (x + y) := by
    refine dvd_trans ?_ (sub_dvd_eval_sub x (x + y) G.derivative)
    have : x - (x + y) = -y := by ring
    rw [this]
    exact (dvd_neg).mpr hy
  refine dvd_add (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_right ?_ _)
  · rw [pow_succ]
    exact mul_dvd_mul hq hd
  · have h3 : PowerSeries.X ^ (n + 1) ∣ -(e * G.eval (x + y)) :=
      (dvd_neg).mpr (dvd_mul_of_dvd_right hq _)
    have h4 := pow_dvd_pow_of_dvd h3 2
    rw [← pow_mul] at h4
    exact dvd_trans (pow_dvd_pow _ (by omega)) h4

theorem powerSeriesDivisibility_2 {K : Type} [Field K] (G : (PowerSeries K)[X]) (x e : PowerSeries K)
    (he : e * G.derivative.eval x = 1) (h0 : PowerSeries.X ∣ G.eval x) (n : ℕ) :
    PowerSeries.X ∣ powerSeries_44 G x e n ∧
      PowerSeries.X ^ (n + 1) ∣ G.eval (x + powerSeries_44 G x e n) := by
  induction n with
  | zero => simpa [powerSeries_44] using h0
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · simp only [powerSeries_44]
      refine dvd_sub ih.1 (dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self _ (by omega)) ih.2) _)
    · simp only [powerSeries_44]
      exact powerSeriesDvdEval G x e _ he ih.1 n ih.2

theorem powerSeriesDivisibility_3 {K : Type} [Field K] (G : (PowerSeries K)[X])
    (x e : PowerSeries K) (he : e * G.derivative.eval x = 1) (h0 : PowerSeries.X ∣ G.eval x)
    (i j : ℕ) (hij : i ≤ j) :
    PowerSeries.X ^ (i + 1) ∣ powerSeries_44 G x e j - powerSeries_44 G x e i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h1 : powerSeries_44 G x e (j + 1) - powerSeries_44 G x e i =
        -(e * G.eval (x + powerSeries_44 G x e j)) +
        (powerSeries_44 G x e j - powerSeries_44 G x e i) := by
      simp only [powerSeries_44]; ring
    rw [h1]
    refine dvd_add ((dvd_neg).mpr (dvd_mul_of_dvd_right ?_ _)) ih
    exact dvd_trans (pow_dvd_pow _ (by omega)) (powerSeriesDivisibility_2 G x e he h0 j).2

theorem valueEqZero_1210 {K : Type} [Field K] (φ : PowerSeries K)
    (h : ∀ n, PowerSeries.X ^ n ∣ φ) : φ = 0 := by
  ext m
  have := PowerSeries.X_pow_dvd_iff.mp (h (m + 1)) m (by omega)
  simpa using this

theorem powerSeriesEqEval_3 {K : Type} [Field K] {G : (PowerSeries K)[X]} {t : K}
    (h0 : (G.map PowerSeries.constantCoeff).eval t = 0)
    (h1 : (G.map PowerSeries.constantCoeff).derivative.eval t ≠ 0) :
    ∃ s : PowerSeries K, PowerSeries.constantCoeff s = t ∧ G.eval s = 0 := by
  have logHeightLeFinrank : ∀ (H : (PowerSeries K)[X]) (y : PowerSeries K),
      PowerSeries.constantCoeff (H.eval y) = (H.map PowerSeries.constantCoeff).eval
        (PowerSeries.constantCoeff y) := by
    intro H y
    rw [eval_map, eval₂_at_apply]
  set x : PowerSeries K := PowerSeries.C t with hx
  have hxc : PowerSeries.constantCoeff x = t := by simp [hx]
  set d := G.derivative.eval x with hd
  have hdc : PowerSeries.constantCoeff d ≠ 0 := by
    rw [hd, logHeightLeFinrank, hxc, ← derivative_map]
    exact h1
  have he : d⁻¹ * G.derivative.eval x = 1 := PowerSeries.inv_mul_cancel d hdc
  have hG0Impl : PowerSeries.X ∣ G.eval x := by
    rw [PowerSeries.X_dvd_iff, logHeightLeFinrank, hxc]
    exact h0
  set Y := powerSeries_44 G x d⁻¹ with hY
  let s' : PowerSeries K := PowerSeries.mk fun m => PowerSeries.coeff m (Y (m + 1))
  have hs' : ∀ n, PowerSeries.X ^ n ∣ s' - Y n := by
    intro n
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    have hc := powerSeriesDivisibility_3 G x d⁻¹ he hG0Impl (m + 1) n (by omega)
    rw [PowerSeries.X_pow_dvd_iff] at hc
    have := hc m (by omega)
    simp only [map_sub, s', PowerSeries.coeff_mk] at this ⊢
    rw [← hY] at this
    linear_combination -this
  have hFinitePlaceIdentity_2 : PowerSeries.constantCoeff s' = 0 := by
    have h := (powerSeriesDivisibility_2 G x d⁻¹ he hG0Impl 1).1
    rw [PowerSeries.X_dvd_iff] at h
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact h
  refine ⟨x + s', by rw [map_add, hxc, hFinitePlaceIdentity_2, add_zero], ?_⟩
  apply valueEqZero_1210
  intro n
  have h2 : G.eval (x + s') = (G.eval (x + s') - G.eval (x + Y n)) + G.eval (x + Y n) := by ring
  rw [h2]
  refine dvd_add (dvd_trans ?_ (sub_dvd_eval_sub _ _ G)) ?_
  · have : x + s' - (x + Y n) = s' - Y n := by ring
    rw [this]
    exact hs' n
  · exact dvd_trans (pow_dvd_pow _ (by omega)) (powerSeriesDivisibility_2 G x d⁻¹ he hG0Impl n).2


theorem mvPolynomialIdentity_647 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (x y w : R) :
    (MvPolynomial.aeval ![C x, C y, X] Φ).eval w = MvPolynomial.aeval ![x, y, w] Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C k => simp [Polynomial.algebraMap_apply]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, Polynomial.eval_mul, hP, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp

theorem existsPadicAlgCl_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {L : Type} [Field L] [Algebra (PadicAlgCl p) L] {x s : L}
    (hx : Transcendental (PadicAlgCl p) x)
    (hNeInProof : mvPolynomialAeval_64 Φ x (algebraMap (PadicAlgCl p) L c / x) ≠ 0)
    (hs : (mvPolynomialAeval_64 Φ x (algebraMap (PadicAlgCl p) L c / x)).eval s = 0) :
    ∃ σ : F →ₐ[PadicAlgCl p] L, σ z = x ∧ σ η = s := by
  let E := (PadicAlgCl p)⟮z⟯
  let ψ : E →ₐ[PadicAlgCl p] L := (((PadicAlgCl p)⟮x⟯.val.comp
    (RatFunc.algEquivOfTranscendental x hx).toAlgHom).comp
    (RatFunc.algEquivOfTranscendental z hE.free).symm.toAlgHom)
  let hEMembership_4 : E := AdjoinSimple.gen _ z
  have hψ : ψ hEMembership_4 = x := by
    show ((RatFunc.algEquivOfTranscendental x hx)
      ((RatFunc.algEquivOfTranscendental z hE.free).symm (AdjoinSimple.gen _ z)) : L) = x
    rw [RatFunc.algEquivOfTranscendental_symm_gen, RatFunc.algEquivOfTranscendental_X]
  let submoduleZMod : E[X] := mvPolynomialAeval_64 Φ hEMembership_4 (algebraMap _ E c / hEMembership_4)
  have hF : submoduleZMod.map (algebraMap E F) = mvPolynomialAeval_64 Φ z (algebraMap _ F c / z) := by
    have h := mvPolynomialCompAevalApplyEq E.val Φ hEMembership_4 (algebraMap _ E c / hEMembership_4)
    refine h.trans ?_
    simp [hEMembership_4, map_div₀]
  have hL : submoduleZMod.map (ψ : E →+* L) = mvPolynomialAeval_64 Φ x (algebraMap _ L c / x) := by
    rw [mvPolynomialCompAevalApplyEq]
    simp [map_div₀, hψ]
  have hAevalEqScaleRootsAevalEqZero : submoduleZMod ≠ 0 := by
    intro h; apply hNeInProof; rw [← hL, h, Polynomial.map_zero]
  have oneLeExpExp : aeval η submoduleZMod = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hF, mvPolynomialAeval_64, eval_sub, eval_X,
      mvPolynomialIdentity_647, ← hE.root, sub_self]
  have hint : IsIntegral E η := (isAlgebraic_iff_isIntegral).mp ⟨submoduleZMod, hAevalEqScaleRootsAevalEqZero, oneLeExpExp⟩
  have htop : E⟮η⟯ = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := PadicAlgCl p),
      IntermediateField.adjoin_adjoin_left, Set.singleton_union]
    exact hE.gen
  have hdegImpl : (minpoly E η).natDegree = submoduleZMod.natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top', ← hE.least,
      ← Polynomial.natDegree_map (f := algebraMap E F) (p := submoduleZMod), hF]
    rfl
  obtain ⟨q, hq⟩ := minpoly.dvd E η oneLeExpExp
  have hm0 : minpoly E η ≠ 0 := minpoly.ne_zero hint
  have hq0Impl : q ≠ 0 := by rintro rfl; exact hAevalEqScaleRootsAevalEqZero (by rw [hq, mul_zero])
  have hNatDegreeStrictBound : q.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul hm0 hq0Impl] at this
    omega
  let _ : Algebra E L := ψ.toRingHom.toAlgebra
  have hmem : s ∈ (minpoly E η).aroots L := by
    rw [Polynomial.mem_aroots]
    refine ⟨hm0, ?_⟩
    have h1 := hs
    rw [← hL, hq, Polynomial.eq_C_of_natDegree_eq_zero hNatDegreeStrictBound, Polynomial.map_mul,
      Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C] at h1
    have hk : (ψ : E →+* L) (q.coeff 0) ≠ 0 := by
      rw [_root_.map_ne_zero]
      intro h0; apply hq0Impl
      rw [Polynomial.eq_C_of_natDegree_eq_zero hNatDegreeStrictBound, h0, map_zero]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact (mul_eq_zero.mp h1).resolve_right hk
  let σ' : E⟮η⟯ →ₐ[E] L := (algHomAdjoinIntegralEquiv E hint).symm ⟨s, hmem⟩
  let intermediateFieldEquivOfEq : F →ₐ[E] L := σ'.comp ((IntermediateField.equivOfEq htop).symm.toAlgHom.comp
    (IntermediateField.topEquiv (F := E) (E := F)).symm.toAlgHom)
  have matrixZMod_47 : ∀ g : E, intermediateFieldEquivOfEq (algebraMap E F g) = ψ g := fun g => intermediateFieldEquivOfEq.commutes g
  refine ⟨{ intermediateFieldEquivOfEq.toRingHom with commutes' := fun k => ?_ }, ?_, ?_⟩
  · change intermediateFieldEquivOfEq (algebraMap _ F k) = _
    rw [IsScalarTower.algebraMap_apply (PadicAlgCl p) E F, matrixZMod_47]
    exact ψ.commutes k
  · change intermediateFieldEquivOfEq z = x
    rw [← hψ, ← matrixZMod_47]
    rfl
  · change intermediateFieldEquivOfEq η = s
    have : ((IntermediateField.equivOfEq htop).symm.toAlgHom.comp
        (IntermediateField.topEquiv (F := E) (E := F)).symm.toAlgHom) η =
      AdjoinSimple.gen E η := rfl
    simp only [intermediateFieldEquivOfEq, AlgHom.comp_apply] at this ⊢
    rw [this]
    exact algHomAdjoinIntegralEquiv_symm_apply_gen E hint ⟨s, hmem⟩



def multiplicativeInProof_10 : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun n := Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd n))
  map_one' := rfl
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp

theorem multiplicativeIdentity_10 (n : Multiplicative ℤ) :
    multiplicativeInProof_10 n = Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd n)) := rfl

theorem strictMonoMultiplicative : StrictMono multiplicativeInProof_10 := by
  intro a b h
  change Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd a)) <
    Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd b))
  rw [Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, h⟩

def withZeroMultiplicative_4 : WithZero (Multiplicative ℤ) →*₀ Γ := WithZero.map' multiplicativeInProof_10

theorem monotoneInProof_58 : Monotone withZeroMultiplicative_4 :=
  WithZero.map'_mono strictMonoMultiplicative.monotone

theorem strictMonoInProof_7 : StrictMono withZeroMultiplicative_4 :=
  WithZero.map'_strictMono strictMonoMultiplicative

theorem valueEqZero_1074 (x : WithZero (Multiplicative ℤ)) : logLeNatAbs (withZeroMultiplicative_4 x) = 0 := by
  induction x using WithZero.expRecOn with
  | zero => simp [logLeNatAbs]
  | exp n =>
    simp [logLeNatAbs, withZeroMultiplicative_4, WithZero.exp, multiplicativeIdentity_10]

theorem primrecSuccIdentity_130 (n : ℤ) : primrecSucc (withZeroMultiplicative_4 (WithZero.exp n)) = -n := by
  simp [primrecSucc, withZeroMultiplicative_4, WithZero.exp, multiplicativeIdentity_10]

theorem existsValuation_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a t : PadicAlgCl p} (ht : ‖t‖ < 1)
    (σ : F →ₐ[PadicAlgCl p] LaurentSeries (PadicAlgCl p))
    (hz : σ z = algebraMap _ _ a +
      ((PowerSeries.X : PowerSeries (PadicAlgCl p)) : LaurentSeries (PadicAlgCl p)))
    (s : PowerSeries (PadicAlgCl p)) (hs : PowerSeries.constantCoeff s = t)
    (hη : σ η = (s : LaurentSeries (PadicAlgCl p))) :
    ∃ u : Valuation F Γ, PlacePadicAlgClCondition z η a u := by
  let v : Valuation (LaurentSeries (PadicAlgCl p)) (WithZero (Multiplicative ℤ)) := Valued.v
  let u : Valuation F Γ := (v.map withZeroMultiplicative_4 monotoneInProof_58).comap (σ : F →+* _)
  have hu : ∀ g, u g = withZeroMultiplicative_4 (v (σ g)) := fun g => rfl
  have hconst : ∀ c : PadicAlgCl p,
      algebraMap (PadicAlgCl p) (LaurentSeries (PadicAlgCl p)) c =
        ((PowerSeries.C c : PowerSeries (PadicAlgCl p)) : LaurentSeries (PadicAlgCl p)) := by
    intro c
    rfl
  have hle1 : ∀ f : PowerSeries (PadicAlgCl p), v (f : LaurentSeries (PadicAlgCl p)) ≤ 1 := by
    intro f
    have := (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero (PadicAlgCl p) (d := 0) f).mpr
      (fun n hn => absurd hn (Nat.not_lt_zero n))
    simpa using this
  refine ⟨u, ⟨⟨fun g => ?_, fun c => ?_⟩, ?_, t, ht, ?_⟩⟩
  · rw [hu]; exact valueEqZero_1074 _
  · rw [hu, AlgHom.commutes]
    by_cases hc : c = 0
    · subst hc; simp [primrecSucc]
    · have h1 : v (algebraMap _ (LaurentSeries (PadicAlgCl p)) c) = 1 := by
        have ha := hle1 (PowerSeries.C c)
        have hb := hle1 (PowerSeries.C c⁻¹)
        rw [← hconst] at ha hb
        have hm : v (algebraMap _ (LaurentSeries (PadicAlgCl p)) c) *
            v (algebraMap _ (LaurentSeries (PadicAlgCl p)) c⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
        exact le_antisymm ha (by
          by_contra hlt'
          have hlt := not_le.mp hlt'
          have := mul_lt_one_of_lt_of_le hlt hb
          rw [hm] at this
          exact lt_irrefl _ this)
      rw [h1, ← WithZero.exp_zero, primrecSuccIdentity_130]
      simp
  · rw [hu, map_sub, hz, AlgHom.commutes, add_sub_cancel_left]
    have : v ((PowerSeries.X : PowerSeries (PadicAlgCl p)) : LaurentSeries (PadicAlgCl p)) =
        WithZero.exp (-1) := by
      simpa using LaurentSeries.valuation_X_pow (PadicAlgCl p) 1
    rw [this, primrecSuccIdentity_130]
    simp
  · rw [hu, map_sub, hη, AlgHom.commutes, hconst, ← map_sub]
    have hvImpl : v (((s - PowerSeries.C t : PowerSeries (PadicAlgCl p)) :
        LaurentSeries (PadicAlgCl p))) ≤ WithZero.exp (-(1 : ℕ) : ℤ) := by
      rw [LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero]
      intro n hn
      obtain rfl : n = 0 := by omega
      simp [hs]
    calc withZeroMultiplicative_4 (v _) ≤ withZeroMultiplicative_4 (WithZero.exp (-(1 : ℕ) : ℤ)) :=
          monotoneInProof_58 hvImpl
      _ < withZeroMultiplicative_4 1 := strictMonoInProof_7 (by
          rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
      _ = 1 := map_one _


theorem transcendentalPadicAlgCl_2 {p : ℕ} [Fact p.Prime] (a : PadicAlgCl p) :
    Transcendental (PadicAlgCl p)
      (((PowerSeries.C a + PowerSeries.X : PowerSeries (PadicAlgCl p))) :
        LaurentSeries (PadicAlgCl p)) := by
  rw [transcendental_iff_injective]
  let φ : (PadicAlgCl p)[X] →ₐ[PadicAlgCl p] LaurentSeries (PadicAlgCl p) :=
    ({ HahnSeries.ofPowerSeries ℤ (PadicAlgCl p) with commutes' := fun k => rfl } :
      PowerSeries (PadicAlgCl p) →ₐ[PadicAlgCl p] LaurentSeries (PadicAlgCl p)).comp
      (Polynomial.coeToPowerSeries.algHom (PadicAlgCl p))
  have key : ∀ P : (PadicAlgCl p)[X], aeval (((PowerSeries.C a + PowerSeries.X :
      PowerSeries (PadicAlgCl p))) : LaurentSeries (PadicAlgCl p)) P = φ (P.comp (X + C a)) := by
    intro P
    rw [Polynomial.comp_eq_aeval, ← Polynomial.aeval_algHom_apply]
    congr 1
    simp [φ, add_comm]
  intro P Q h
  rw [key, key] at h
  have h2 : P.comp (X + C a) = Q.comp (X + C a) :=
    Polynomial.coe_injective (PadicAlgCl p) (HahnSeries.ofPowerSeries_injective h)
  have h3 := congrArg (fun R : (PadicAlgCl p)[X] => R.comp (X - C a)) h2
  simpa [Polynomial.comp_assoc] using h3

theorem existsValuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {a : PadicAlgCl p} (ha : subalgebraInProof c a) : ∃ u : Valuation F Γ, PlacePadicAlgClCondition z η a u := by
  obtain ⟨ha1Impl, hca⟩ := ha
  have hy : ‖c / a‖ < 1 := by
    rcases hca with rfl | hlt
    · simp
    · have ha0 : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg c) hlt
      rw [norm_div, div_lt_one ha0]
      exact hlt
  obtain ⟨t, ht, hgt, hdt⟩ := evalEqDerivative_11 hE.int hE.zero hE.one ha1Impl hy
  let A : PowerSeries (PadicAlgCl p) := PowerSeries.C a + PowerSeries.X
  let B : PowerSeries (PadicAlgCl p) := PowerSeries.C c * A⁻¹
  let G := mvPolynomialAeval_64 Φ A B
  have hA0Impl : PowerSeries.constantCoeff A = a := by simp [A]
  let κ : PowerSeries (PadicAlgCl p) →ₐ[PadicAlgCl p] PadicAlgCl p :=
    { PowerSeries.constantCoeff with commutes' := fun k => by simp }
  have hG : G.map PowerSeries.constantCoeff = mvPolynomialAeval_64 Φ a (c / a) := by
    refine (mvPolynomialCompAevalApplyEq κ Φ A B).trans ?_
    congr 1
    change PowerSeries.constantCoeff (PowerSeries.C c * A⁻¹) = c / a
    rw [map_mul, PowerSeries.constantCoeff_inv, hA0Impl, PowerSeries.constantCoeff_C, div_eq_mul_inv]
  obtain ⟨s, hs0, hsG⟩ := powerSeriesEqEval_3 (G := G) (t := t) (by rw [hG]; exact hgt)
    (by rw [hG]; exact hdt)
  let ι' : PowerSeries (PadicAlgCl p) →ₐ[PadicAlgCl p] LaurentSeries (PadicAlgCl p) :=
    { HahnSeries.ofPowerSeries ℤ (PadicAlgCl p) with commutes' := fun k => rfl }
  have hAlgebraMapIdentity_8 : ι' B = algebraMap _ _ c / ι' A := by
    rcases hca with rfl | hlt
    · simp [B]
    · have ha0 : a ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hlt
        exact absurd hlt (not_lt.mpr (norm_nonneg c))
      have hIntegrableGtMul_2 : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel A (by rw [hA0Impl]; exact ha0)
      have hIsLocalizationIdentity : ι' A ≠ 0 := by
        intro h0
        have h1 := congrArg ι' hIntegrableGtMul_2
        rw [map_mul, h0, zero_mul, map_one] at h1
        exact zero_ne_one h1
      rw [eq_div_iff hIsLocalizationIdentity, show B = PowerSeries.C c * A⁻¹ from rfl, map_mul, mul_assoc, ← map_mul,
        mul_comm A⁻¹, hIntegrableGtMul_2, map_one, mul_one]
      rfl
  have logMax_19 : G.map (ι' : PowerSeries (PadicAlgCl p) →+* _) =
      mvPolynomialAeval_64 Φ (ι' A) (algebraMap _ _ c / ι' A) := by
    rw [mvPolynomialCompAevalApplyEq, hAlgebraMapIdentity_8]
  have hsL : (mvPolynomialAeval_64 Φ (ι' A) (algebraMap _ _ c / ι' A)).eval (ι' s) = 0 := by
    rw [← logMax_19, Polynomial.eval_map]
    change Polynomial.eval₂ (ι' : PowerSeries (PadicAlgCl p) →+* LaurentSeries (PadicAlgCl p))
      ((ι' : PowerSeries (PadicAlgCl p) →+* LaurentSeries (PadicAlgCl p)) s) G = 0
    rw [Polynomial.eval₂_at_apply, hsG, map_zero]
  have hNeInProof : mvPolynomialAeval_64 Φ (ι' A) (algebraMap _ _ c / ι' A) ≠ 0 := by
    rw [← logMax_19]
    intro h0
    apply hdt
    have hinj : Function.Injective
        (ι' : PowerSeries (PadicAlgCl p) →+* LaurentSeries (PadicAlgCl p)) :=
      HahnSeries.ofPowerSeries_injective
    have hG0Impl : G = 0 := Polynomial.map_injective _ hinj (by rw [h0, Polynomial.map_zero])
    rw [← hG, hG0Impl]
    simp
  obtain ⟨σ, hAlgebraMapIdentity_11, hMulIdentity_22⟩ := existsPadicAlgCl_2 hE (transcendentalPadicAlgCl_2 a) hNeInProof hsL
  refine existsValuation_3 ht σ ?_ s hs0 hMulIdentity_22
  rw [hAlgebraMapIdentity_11]
  change HahnSeries.ofPowerSeries ℤ _ (PowerSeries.C a + PowerSeries.X) = _
  rw [map_add]
  rfl

theorem oneIdentity_216 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : primrecSucc γ = 0) : γ = 1 := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, dif_neg h0, WithZero.unzero_coe] at hl ho
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by omega
  have : Multiplicative.toAdd g = toLex (0, 0) := by
    rw [← toLex_ofLex (Multiplicative.toAdd g)]; congr 1; ext <;> simp [hl, h2]
  have : g = 1 := by
    rw [← ofAdd_toAdd g, this]; rfl
  rw [this]; rfl

theorem multiplicativeIdentity_26 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, dif_neg h0, WithZero.unzero_coe] at hl ⊢
  congr 1
  rw [← ofAdd_toAdd g]
  congr 1
  rw [← toLex_ofLex (Multiplicative.toAdd g)]
  simp [← hl]

theorem multiplicativeIff_7 (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a < b := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem multiplicativeIdentity_37 (a : ℤ) (N : ℕ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ^ N =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), N * a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  induction N with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ, ih, ← WithZero.coe_mul, ← ofAdd_add]
    congr 2
    push_cast
    rw [add_mul, one_mul, ← toLex_add, Prod.mk_add_mk, add_zero]

theorem oneStrictBound_117 {γ : Γ} (hl : logLeNatAbs γ = 0) (ho : primrecSucc γ = 1) : γ < 1 := by
  have h0 : γ ≠ 0 := by rintro rfl; simp [primrecSucc] at ho
  rw [multiplicativeIdentity_26 h0 hl, ho]
  have : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [this, multiplicativeIff_7]
  norm_num

theorem powStrictBound_89 {γ δ : Γ} (hγ : logLeNatAbs γ = 0) (hδ : logLeNatAbs δ = 0) (hValueNonneg : δ ≠ 0) (h1 : γ < 1) :
    ∃ N : ℕ, γ ^ N < δ := by
  by_cases hValueNonneg_24 : γ = 0
  · exact ⟨1, by rw [hValueNonneg_24, pow_one]; exact zero_lt_iff.mpr hValueNonneg⟩
  rw [multiplicativeIdentity_26 hValueNonneg_24 hγ] at h1 ⊢
  rw [multiplicativeIdentity_26 hValueNonneg hδ]
  have : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [this, multiplicativeIff_7] at h1
  refine ⟨(primrecSucc δ).natAbs + 1, ?_⟩
  rw [multiplicativeIdentity_37, multiplicativeIff_7]
  push_cast
  have hk : 1 ≤ primrecSucc γ := by omega
  have h3 := abs_nonneg (primrecSucc δ)
  have h4 := le_abs_self (primrecSucc δ)
  nlinarith [mul_nonneg (add_nonneg h3 zero_le_one) (sub_nonneg.mpr hk)]

theorem mvPolynomialBound_45 {σ R L Γ₀ : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation L Γ₀)
    (hR : ∀ s : R, v (algebraMap R L s) ≤ 1) (X Y : σ → L) (hX : ∀ i, v (X i) ≤ 1)
    (hY : ∀ i, v (Y i) ≤ 1) (ε : Γ₀) (h : ∀ i, v (X i - Y i) ≤ ε) (P : MvPolynomial σ R) :
    v (MvPolynomial.aeval X P) ≤ 1 ∧ v (MvPolynomial.aeval Y P) ≤ 1 ∧
      v (MvPolynomial.aeval X P - MvPolynomial.aeval Y P) ≤ ε := by
  induction P using MvPolynomial.induction_on with
  | C s => simp only [MvPolynomial.aeval_C, sub_self, map_zero]; exact ⟨hR s, hR s, zero_le'⟩
  | add P Q hP hQ =>
    simp only [map_add]
    refine ⟨(v.map_add _ _).trans (max_le hP.1 hQ.1), (v.map_add _ _).trans (max_le hP.2.1 hQ.2.1),
      ?_⟩
    rw [add_sub_add_comm]
    exact (v.map_add _ _).trans (max_le hP.2.2 hQ.2.2)
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine ⟨?_, ?_, ?_⟩
    · simpa using mul_le_mul' hP.1 (hX i)
    · simpa using mul_le_mul' hP.2.1 (hY i)
    · have e : MvPolynomial.aeval X P * X i - MvPolynomial.aeval Y P * Y i =
          (MvPolynomial.aeval X P - MvPolynomial.aeval Y P) * X i +
            MvPolynomial.aeval Y P * (X i - Y i) := by ring
      rw [e]
      refine (v.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · simpa using mul_le_mul' hP.2.2 (hX i)
      · simpa using mul_le_mul' hP.2.1 (h i)

theorem aevalBound_14 {R L Γ₀ : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation L Γ₀)
    (hR : ∀ s : R, v (algebraMap R L s) ≤ 1) (x y : L) (hx : v x ≤ 1) (hy : v y ≤ 1)
    (P : R[X]) : v (aeval x P) ≤ 1 ∧ v (aeval y P) ≤ 1 ∧ v (aeval x P - aeval y P) ≤ v (x - y) := by
  induction P using Polynomial.induction_on with
  | C s => simp only [aeval_C, sub_self, map_zero]; exact ⟨hR s, hR s, zero_le'⟩
  | add P Q hP hQ =>
    simp only [map_add]
    refine ⟨(v.map_add _ _).trans (max_le hP.1 hQ.1), (v.map_add _ _).trans (max_le hP.2.1 hQ.2.1),
      ?_⟩
    rw [add_sub_add_comm]
    exact (v.map_add _ _).trans (max_le hP.2.2 hQ.2.2)
  | monomial n s hP =>
    have e : ∀ u : L, aeval u (C s * X ^ (n + 1)) = aeval u (C s * X ^ n) * u := by
      intro u; simp [pow_succ, mul_assoc]
    rw [e x, e y]
    refine ⟨?_, ?_, ?_⟩
    · simpa using mul_le_mul' hP.1 hx
    · simpa using mul_le_mul' hP.2.1 hy
    · have e2 : aeval x (C s * X ^ n) * x - aeval y (C s * X ^ n) * y =
          (aeval x (C s * X ^ n) - aeval y (C s * X ^ n)) * x +
            aeval y (C s * X ^ n) * (x - y) := by
        ring
      rw [e2]
      refine (v.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · exact (mul_le_mul' hP.2.2 hx).trans (by rw [mul_one])
      · exact (mul_le_mul' hP.2.1 le_rfl).trans (by rw [one_mul])

theorem mvPolynomialEqAlgebraMap_40 {σ R L : Type*} [CommRing R] [CommRing L] [Algebra R L] (Z : σ → R)
    (P : MvPolynomial σ R) :
    MvPolynomial.aeval (fun i => algebraMap R L (Z i)) P =
      algebraMap R L (MvPolynomial.eval Z P) := by
  have := MvPolynomial.aeval_algebraMap_apply L Z P
  simpa [Function.comp_def, MvPolynomial.coe_aeval_eq_eval] using this

theorem mvPolynomialLeMul_5 {R L Γ₀ : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation L Γ₀)
    (hR : ∀ s : R, v (algebraMap R L s) ≤ 1) (X Y : Fin 3 → L) (Z : Fin 3 → R)
    (hX : ∀ i, v (X i) ≤ 1) (hY : ∀ i, v (Y i) ≤ 1) (hXY : ∀ i, i ≠ 2 → X i = Y i) (ε : Γ₀)
    (hXZ : ∀ i, v (X i - algebraMap R L (Z i)) ≤ ε) (algebraMapInProof_154 : ∀ i, v (Y i - algebraMap R L (Z i)) ≤ ε)
    (P : MvPolynomial (Fin 3) R) :
    v (MvPolynomial.aeval X P - MvPolynomial.aeval Y P -
      (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P))) ≤
      v (X 2 - Y 2) * ε := by
  have hZImpl : ∀ i, v (algebraMap R L (Z i)) ≤ 1 := fun i => hR _
  induction P using MvPolynomial.induction_on with
  | C s => simp
  | add P Q hP hQ =>
    have e : MvPolynomial.aeval X (P + Q) - MvPolynomial.aeval Y (P + Q) -
        (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 (P + Q))) =
        (MvPolynomial.aeval X P - MvPolynomial.aeval Y P -
          (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P))) +
        (MvPolynomial.aeval X Q - MvPolynomial.aeval Y Q -
          (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 Q))) := by
      simp only [map_add]; ring
    rw [e]
    exact (v.map_add _ _).trans (max_le hP hQ)
  | mul_X P j hP =>
    have hPY := (mvPolynomialBound_45 v hR Y (fun i => algebraMap R L (Z i)) hY hZImpl ε algebraMapInProof_154 P).2.2
    rw [mvPolynomialEqAlgebraMap_40] at hPY
    have hp' := hR (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P))
    rcases eq_or_ne j 2 with rfl | hj
    · have e : MvPolynomial.aeval X (P * MvPolynomial.X 2) -
          MvPolynomial.aeval Y (P * MvPolynomial.X 2) - (X 2 - Y 2) *
            algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 (P * MvPolynomial.X 2))) =
          (MvPolynomial.aeval X P - MvPolynomial.aeval Y P -
            (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P))) * X 2 +
          (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P)) *
            (X 2 - algebraMap R L (Z 2)) +
          (X 2 - Y 2) * (MvPolynomial.aeval Y P - algebraMap R L (MvPolynomial.eval Z P)) := by
        simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_eq_same, smul_eq_mul,
          map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, map_one]
        ring
      rw [e]
      refine (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le ?_ ?_)) ?_) <;>
        simp only [map_mul]
      · exact (mul_le_mul' hP (hX 2)).trans (by rw [mul_one])
      · exact (mul_le_mul' (mul_le_mul' le_rfl hp') (hXZ 2)).trans (by rw [mul_one])
      · exact mul_le_mul' le_rfl hPY
    · have hEvalAddMonoidHomIdentity := hXY j hj
      have e : MvPolynomial.aeval X (P * MvPolynomial.X j) -
          MvPolynomial.aeval Y (P * MvPolynomial.X j) - (X 2 - Y 2) *
            algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 (P * MvPolynomial.X j))) =
          (MvPolynomial.aeval X P - MvPolynomial.aeval Y P -
            (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P))) * X j +
          (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P)) *
            (X j - algebraMap R L (Z j)) := by
        simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hj, smul_eq_mul,
          map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, map_zero, mul_zero, zero_add]
        rw [← hEvalAddMonoidHomIdentity]
        ring
      rw [e]
      refine (v.map_add _ _).trans (max_le ?_ ?_) <;> simp only [map_mul]
      · exact (mul_le_mul' hP (hX j)).trans (by rw [mul_one])
      · exact (mul_le_mul' (mul_le_mul' le_rfl hp') (hXZ j)).trans (by rw [mul_one])

theorem mvPolynomialBound_51 {R L Γ₀ : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation L Γ₀)
    (hR : ∀ s : R, v (algebraMap R L s) ≤ 1) (X : Fin 3 → L) (ε : Γ₀) (hε : ε ≤ 1)
    (hX : ∀ i, v (X i) ≤ ε) (P : MvPolynomial (Fin 3) R) :
    v (MvPolynomial.aeval X (MvPolynomial.pderiv 2 P) -
      algebraMap R L (P.coeff (Finsupp.single 2 1))) ≤ ε := by
  have hX1 : ∀ i, v (X i) ≤ 1 := fun i => (hX i).trans hε
  induction P using MvPolynomial.induction_on with
  | C s =>
    have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [MvPolynomial.coeff_C, h0]
  | add P Q hP hQ =>
    simp only [map_add, MvPolynomial.coeff_add]
    rw [add_sub_add_comm]
    exact (v.map_add _ _).trans (max_le hP hQ)
  | mul_X P j _ =>
    have hd := (mvPolynomialBound_45 v hR X X hX1 hX1 1 (fun _ => by simp) (MvPolynomial.pderiv 2 P)).1
    rw [MvPolynomial.coeff_mul_X']
    rcases eq_or_ne j 2 with rfl | hj
    · have h0 := (mvPolynomialBound_45 v hR X 0 hX1 (fun _ => by simp) ε
        (fun i => by simpa using hX i) P).2.2
      rw [MvPolynomial.aeval_zero] at h0
      have e : MvPolynomial.aeval X (MvPolynomial.pderiv 2 (P * MvPolynomial.X 2)) -
          algebraMap R L (if (2 : Fin 3) ∈ (Finsupp.single (2 : Fin 3) 1).support then
            P.coeff (Finsupp.single 2 1 - Finsupp.single 2 1) else 0) =
          (MvPolynomial.aeval X P - algebraMap R L (MvPolynomial.constantCoeff P)) +
            X 2 * MvPolynomial.aeval X (MvPolynomial.pderiv 2 P) := by
        simp [Derivation.leibniz, MvPolynomial.pderiv_X, MvPolynomial.constantCoeff_eq]
        ring
      rw [e]
      refine (v.map_add _ _).trans (max_le h0 ?_)
      rw [map_mul]
      exact (mul_le_mul' (hX 2) hd).trans (by rw [mul_one])
    · have e : MvPolynomial.aeval X (MvPolynomial.pderiv 2 (P * MvPolynomial.X j)) -
          algebraMap R L (if j ∈ (Finsupp.single (2 : Fin 3) 1).support then
            P.coeff (Finsupp.single 2 1 - Finsupp.single j 1) else 0) =
            X j * MvPolynomial.aeval X (MvPolynomial.pderiv 2 P) := by
        have : j ∉ (Finsupp.single (2 : Fin 3) 1).support := by
          simp [Finsupp.mem_support_iff, Finsupp.single_apply, Ne.symm hj, hj]
        simp [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hj, this, hj]
      rw [e, map_mul]
      exact (mul_le_mul' (hX j) hd).trans (by rw [mul_one])

theorem subLeAlgebraMap {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    (hK : ∀ s : K, v (algebraMap K F s) ≤ 1) (hK1 : ∀ s : K, s ≠ 0 → v (algebraMap K F s) = 1)
    (Φ : MvPolynomial (Fin 3) K) (z w η : F) (a b t : K) (hz : v z ≤ 1) (hw : v w ≤ 1)
    (hwb : v (w - algebraMap K F b) ≤ v (z - algebraMap K F a))
    (hε : v (z - algebraMap K F a) < 1)
    (hη : η = MvPolynomial.aeval ![z, w, η] Φ) (ht : t = MvPolynomial.eval ![a, b, t] Φ)
    (hd : 1 - MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ) ≠ 0)
    (algebraMapInProof_172 : v (η - algebraMap K F t) < 1) (x : ℕ → F) (hx0 : x 0 = algebraMap K F t)
    (hxs : ∀ k, x (k + 1) = x k - (x k - MvPolynomial.aeval ![z, w, x k] Φ) /
      algebraMap K F (1 - MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ))) :
    ∀ N : ℕ, v (η - x N) ≤ v (z - algebraMap K F a) ^ (N + 1) := by
  obtain ⟨ε, univErase_21⟩ : ∃ ε, ε = v (z - algebraMap K F a) := ⟨_, rfl⟩
  rw [← univErase_21] at hwb hε ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ) := ⟨_, rfl⟩
  rw [← hq] at hd hxs
  have hD : v (algebraMap K F (1 - q)) = 1 := hK1 _ hd
  have hD0 : algebraMap K F (1 - q) ≠ 0 := by
    intro h; rw [h, map_zero] at hD; exact zero_ne_one hD
  have hD' : algebraMap K F (1 - q) = 1 - algebraMap K F q := by rw [map_sub, map_one]
  have hAckMembershipIdentity : v η ≤ 1 := by
    have : η = (η - algebraMap K F t) + algebraMap K F t := by ring
    rw [this]; exact (v.map_add _ _).trans (max_le algebraMapInProof_172.le (hK t))
  have hAlgebraMapNeMapNeZero_3 := congrArg (algebraMap K F) ht
  have step1Impl : v (η - algebraMap K F t) ≤ ε := by
    obtain ⟨e, he⟩ : ∃ e, e = v (η - algebraMap K F t) := ⟨_, rfl⟩
    rw [← he] at algebraMapInProof_172 ⊢
    have hSubMemPow : max ε e < 1 := max_lt hε algebraMapInProof_172
    have h3 := mvPolynomialLeMul_5 v hK ![z, w, η] ![z, w, algebraMap K F t] ![a, b, t]
      (by intro i; fin_cases i <;> simp [hz, hw, hAckMembershipIdentity])
      (by intro i; fin_cases i <;> simp [hz, hw, hK])
      (by intro i hi; fin_cases i <;> first | rfl | exact absurd rfl hi) (max ε e)
      (by intro i; fin_cases i <;> simp [← univErase_21, ← he, hwb.trans (le_max_left _ _)])
      (by intro i; fin_cases i <;> simp [← univErase_21, hwb.trans (le_max_left _ _)]) Φ
    change v (MvPolynomial.aeval ![z, w, η] Φ - MvPolynomial.aeval ![z, w, algebraMap K F t] Φ -
      (η - algebraMap K F t) * algebraMap K F
        (MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ))) ≤
        v (η - algebraMap K F t) * max ε e at h3
    rw [← hq, ← he] at h3
    have hl := (mvPolynomialBound_45 v hK ![z, w, algebraMap K F t]
      (fun i => algebraMap K F (![a, b, t] i))
      (by intro i; fin_cases i <;> simp [hz, hw, hK]) (fun i => hK _) ε
      (by intro i; fin_cases i <;> simp [← univErase_21, hwb]) Φ).2.2
    rw [mvPolynomialEqAlgebraMap_40] at hl
    have key : (η - algebraMap K F t) * algebraMap K F (1 - q) =
        (MvPolynomial.aeval ![z, w, η] Φ - MvPolynomial.aeval ![z, w, algebraMap K F t] Φ -
          (η - algebraMap K F t) * algebraMap K F q) +
        (MvPolynomial.aeval ![z, w, algebraMap K F t] Φ -
          algebraMap K F (MvPolynomial.eval ![a, b, t] Φ)) := by
      rw [hD']; linear_combination hη - hAlgebraMapNeMapNeZero_3
    have hb : e ≤ max (e * max ε e) ε := by
      have := congrArg v key
      rw [map_mul, hD, mul_one] at this
      rw [← he] at this
      exact this.le.trans ((v.map_add _ _).trans (max_le_max h3 hl))
    by_contra hNeInProof
    push_neg at hNeInProof
    have hpos : 0 < e := lt_of_le_of_lt zero_le' hNeInProof
    rcases le_max_iff.mp hb with h | h
    · exact absurd h (not_le.mpr (mul_lt_of_lt_one_right hpos hSubMemPow))
    · exact absurd h (not_le.mpr hNeInProof)
  intro N
  induction N with
  | zero => rw [hx0, zero_add, pow_one]; exact step1Impl
  | succ k ih =>
    have hPowEqPowLeOfLeOne : ε ^ (k + 1) ≤ ε := pow_le_of_le_one zero_le' hε.le (Nat.succ_ne_zero k)
    have hxk : v (x k - algebraMap K F t) ≤ ε := by
      have : x k - algebraMap K F t = -(η - x k) + (η - algebraMap K F t) := by ring
      rw [this]
      exact (v.map_add _ _).trans (max_le (by rw [v.map_neg]; exact ih.trans hPowEqPowLeOfLeOne) step1Impl)
    have hByIdentity_531 : v (x k) ≤ 1 := by
      have : x k = (x k - algebraMap K F t) + algebraMap K F t := by ring
      rw [this]; exact (v.map_add _ _).trans (max_le (hxk.trans hε.le) (hK t))
    have h3 := mvPolynomialLeMul_5 v hK ![z, w, η] ![z, w, x k] ![a, b, t]
      (by intro i; fin_cases i <;> simp [hz, hw, hAckMembershipIdentity])
      (by intro i; fin_cases i <;> simp [hz, hw, hByIdentity_531])
      (by intro i hi; fin_cases i <;> first | rfl | exact absurd rfl hi) ε
      (by intro i; fin_cases i <;> simp [← univErase_21, hwb, step1Impl])
      (by intro i; fin_cases i <;> simp [← univErase_21, hwb, hxk]) Φ
    change v (MvPolynomial.aeval ![z, w, η] Φ - MvPolynomial.aeval ![z, w, x k] Φ -
      (η - x k) * algebraMap K F
        (MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ))) ≤ v (η - x k) * ε at h3
    rw [← hq] at h3
    have e1 : (x k - MvPolynomial.aeval ![z, w, x k] Φ) / algebraMap K F (1 - q) *
        algebraMap K F (1 - q) = x k - MvPolynomial.aeval ![z, w, x k] Φ := div_mul_cancel₀ _ hD0
    have key : (η - x (k + 1)) * algebraMap K F (1 - q) =
        MvPolynomial.aeval ![z, w, η] Φ - MvPolynomial.aeval ![z, w, x k] Φ -
          (η - x k) * algebraMap K F q := by
      rw [hxs k]
      linear_combination e1 + (η - x k) * hD' + hη
    have := congrArg v key
    rw [map_mul, hD, mul_one] at this
    rw [this, pow_succ]
    exact h3.trans (mul_le_mul' ih le_rfl)

theorem normedFieldEqNorm_2 {p : ℕ} [Fact p.Prime] (x : PadicAlgCl p) :
    ((NormedField.valuation x : NNReal) : ℝ) = ‖x‖ := by
  rw [NormedField.valuation_apply, coe_nnnorm]

theorem existsMvPolynomialNormedField {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) :
    ∃ Ψ : MvPolynomial (Fin 3) (NormedField.valuation (K := PadicAlgCl p)).valuationSubring,
      MvPolynomial.map (algebraMap _ (PadicAlgCl p)) Ψ = Φ := by
  have : Φ ∈ Set.range (MvPolynomial.map (algebraMap
      (NormedField.valuation (K := PadicAlgCl p)).valuationSubring (PadicAlgCl p))) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro s hs
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hs
    refine ⟨⟨Φ.coeff m, ?_⟩, rfl⟩
    rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe, normedFieldEqNorm_2, NNReal.coe_one]
    exact hint m
  exact this

theorem mvPolynomialLtOne_10 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (honeImpl : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    {a b t : PadicAlgCl p} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    ‖MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ)‖ < 1 := by
  have valuationLtOne_10 : ∀ x : PadicAlgCl p, ‖x‖ < 1 → NormedField.valuation x < 1 := fun x hx => by
    rw [← NNReal.coe_lt_coe, normedFieldEqNorm_2, NNReal.coe_one]; exact hx
  obtain ⟨Ψ, rfl⟩ := existsMvPolynomialNormedField Φ hint
  have hR : ∀ s : (NormedField.valuation (K := PadicAlgCl p)).valuationSubring,
      NormedField.valuation (algebraMap _ (PadicAlgCl p) s) ≤ 1 :=
    fun s => (Valuation.mem_valuationSubring_iff _ _).mp s.2
  set ε := max (NormedField.valuation a) (max (NormedField.valuation b) (NormedField.valuation t))
  have hε : ε < 1 := max_lt (valuationLtOne_10 a ha) (max_lt (valuationLtOne_10 b hb) (valuationLtOne_10 t ht))
  have h := mvPolynomialBound_51 NormedField.valuation hR ![a, b, t] ε hε.le
    (by intro i; fin_cases i <;> simp [ε]) Ψ
  rw [MvPolynomial.coeff_map] at honeImpl
  rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  have hc := valuationLtOne_10 _ honeImpl
  have : NormedField.valuation (MvPolynomial.aeval ![a, b, t] (MvPolynomial.pderiv 2 Ψ)) < 1 := by
    have e : MvPolynomial.aeval ![a, b, t] (MvPolynomial.pderiv 2 Ψ) =
        (MvPolynomial.aeval ![a, b, t] (MvPolynomial.pderiv 2 Ψ) -
          algebraMap _ (PadicAlgCl p) (Ψ.coeff (Finsupp.single 2 1))) +
          algebraMap _ (PadicAlgCl p) (Ψ.coeff (Finsupp.single 2 1)) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (h.trans_lt hε) hc)
  rw [← NNReal.coe_lt_coe, normedFieldEqNorm_2, NNReal.coe_one] at this
  exact this

theorem tIdentity_43 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (honeImpl : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    {a b t t' : PadicAlgCl p} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) (ht' : ‖t'‖ < 1)
    (h : t = MvPolynomial.eval ![a, b, t] Φ) (h' : t' = MvPolynomial.eval ![a, b, t'] Φ) :
    t = t' := by
  have valuationLtOne_10 : ∀ x : PadicAlgCl p, ‖x‖ < 1 → NormedField.valuation x < 1 := fun x hx => by
    rw [← NNReal.coe_lt_coe, normedFieldEqNorm_2, NNReal.coe_one]; exact hx
  have hq := valuationLtOne_10 _ (mvPolynomialLtOne_10 Φ hint honeImpl ha hb ht')
  obtain ⟨Ψ, rfl⟩ := existsMvPolynomialNormedField Φ hint
  have hR : ∀ s : (NormedField.valuation (K := PadicAlgCl p)).valuationSubring,
      NormedField.valuation (algebraMap _ (PadicAlgCl p) s) ≤ 1 :=
    fun s => (Valuation.mem_valuationSubring_iff _ _).mp s.2
  have mem : ∀ x : PadicAlgCl p, ‖x‖ < 1 →
      x ∈ (NormedField.valuation (K := PadicAlgCl p)).valuationSubring := fun x hx =>
    (Valuation.mem_valuationSubring_iff _ _).mpr (valuationLtOne_10 x hx).le
  have ev : ∀ (X : Fin 3 → PadicAlgCl p)
      (P : MvPolynomial (Fin 3) (NormedField.valuation (K := PadicAlgCl p)).valuationSubring),
      MvPolynomial.eval X (MvPolynomial.map
      (algebraMap (NormedField.valuation (K := PadicAlgCl p)).valuationSubring (PadicAlgCl p)) P) =
      MvPolynomial.aeval X P := fun X P => by rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  rw [ev] at h h'
  rw [MvPolynomial.pderiv_map, ev] at hq
  let Z : Fin 3 → (NormedField.valuation (K := PadicAlgCl p)).valuationSubring :=
    ![⟨a, mem a ha⟩, ⟨b, mem b hb⟩, ⟨t', mem t' ht'⟩]
  have hZImpl : (fun i => algebraMap _ (PadicAlgCl p) (Z i)) = ![a, b, t'] := by
    funext i; fin_cases i <;> rfl
  have hAlgebraicIndependentGt : ∀ i, algebraMap _ (PadicAlgCl p) (Z i) = ![a, b, t'] i := fun i => congrFun hZImpl i
  have hX : ∀ i, NormedField.valuation (![a, b, t] i) ≤ 1 := by
    intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> exact (valuationLtOne_10 _ (by assumption)).le
  have hY : ∀ i, NormedField.valuation (![a, b, t'] i) ≤ 1 := by
    intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> exact (valuationLtOne_10 _ (by assumption)).le
  have h3 := mvPolynomialLeMul_5 NormedField.valuation hR ![a, b, t] ![a, b, t'] Z hX hY
    (by intro i hi; fin_cases i <;> first | rfl | exact absurd rfl hi)
    (NormedField.valuation (t - t'))
    (by intro i; rw [hAlgebraicIndependentGt]; fin_cases i <;> simp)
    (by intro i; rw [hAlgebraicIndependentGt]; fin_cases i <;> simp) Ψ
  rw [← mvPolynomialEqAlgebraMap_40, hZImpl] at h3
  change NormedField.valuation (MvPolynomial.aeval ![a, b, t] Ψ - MvPolynomial.aeval ![a, b, t'] Ψ -
    (t - t') * MvPolynomial.aeval ![a, b, t'] (MvPolynomial.pderiv 2 Ψ)) ≤
    NormedField.valuation (t - t') * NormedField.valuation (t - t') at h3
  rw [← h, ← h'] at h3
  have e : t - t' - (t - t') * MvPolynomial.aeval ![a, b, t'] (MvPolynomial.pderiv 2 Ψ) =
      (t - t') * (1 - MvPolynomial.aeval ![a, b, t'] (MvPolynomial.pderiv 2 Ψ)) := by ring
  rw [e, map_mul, Valuation.map_one_sub_of_lt _ hq, mul_one] at h3
  by_contra hNeInProof
  have hpos : 0 < NormedField.valuation (t - t') :=
    (Valuation.pos_iff _).mpr (sub_ne_zero.mpr hNeInProof)
  have hlt : NormedField.valuation (t - t') < 1 := by
    have : t - t' = t + (-t') := sub_eq_add_neg t t'
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt (valuationLtOne_10 t ht) (by rw [Valuation.map_neg]; exact valuationLtOne_10 t' ht'))
  exact absurd h3 (not_le.mpr (mul_lt_of_lt_one_right hpos hlt))

theorem aevalEqAlgebraMap_54 {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    (hK : ∀ s : K, v (algebraMap K F s) ≤ 1) (hK1 : ∀ s : K, s ≠ 0 → v (algebraMap K F s) = 1)
    (z : F) (a : K) (hε : v (z - algebraMap K F a) < 1) (P : K[X]) (hP : P ≠ 0) :
    v (aeval z P) = v (z - algebraMap K F a) ^ P.rootMultiplicity a := by
  obtain ⟨Q, hQ, hdvd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP a
  have hQa : Q.eval a ≠ 0 := fun h => hdvd (Polynomial.dvd_iff_isRoot.mpr h)
  have hz : v z ≤ 1 := by
    have : z = (z - algebraMap K F a) + algebraMap K F a := by ring
    rw [this]; exact (v.map_add _ _).trans (max_le hε.le (hK a))
  have hl := (aevalBound_14 v hK z (algebraMap K F a) hz (hK a) Q).2.2
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at hl
  have comapAlgebraMap_11 : v (aeval z Q) = 1 := by
    rw [← hK1 _ hQa]
    exact v.map_eq_of_sub_lt (hl.trans_lt (hε.trans_le (hK1 _ hQa).ge))
  conv_lhs => rw [hQ]
  rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_pow, comapAlgebraMap_11, mul_one]

theorem iffIntermediateFieldMemAdjoinSimple_2 {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F]
    [LinearOrderedCommGroupWithZero Γ₀] (u u' : Valuation F Γ₀)
    (hK : ∀ s : K, u (algebraMap K F s) ≤ 1) (hK1 : ∀ s : K, s ≠ 0 → u (algebraMap K F s) = 1)
    (hK' : ∀ s : K, u' (algebraMap K F s) ≤ 1)
    (algebraMapInProof_176 : ∀ s : K, s ≠ 0 → u' (algebraMap K F s) = 1)
    (z : F) (a : K) (hπ : z - algebraMap K F a ≠ 0) (hε : u (z - algebraMap K F a) < 1)
    (hε' : u' (z - algebraMap K F a) < 1) (B : F) (hB : B ∈ K⟮z⟯) : u B ≤ 1 ↔ u' B ≤ 1 := by
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K B).mp hB
  by_cases hP : P = 0
  · simp [hP]
  by_cases hQ : Q = 0
  · simp [hQ]
  have key : ∀ w : Valuation F Γ₀, (∀ s : K, w (algebraMap K F s) ≤ 1) →
      (∀ s : K, s ≠ 0 → w (algebraMap K F s) = 1) → w (z - algebraMap K F a) < 1 →
      (w (aeval z P / aeval z Q) ≤ 1 ↔ Q.rootMultiplicity a ≤ P.rootMultiplicity a) := by
    intro w h1 h2 h3
    have h0 : 0 < w (z - algebraMap K F a) := (Valuation.pos_iff w).mpr hπ
    rw [map_div₀, aevalEqAlgebraMap_54 w h1 h2 z a h3 P hP, aevalEqAlgebraMap_54 w h1 h2 z a h3 Q hQ,
      div_le_one₀ (pow_pos h0 _), pow_le_pow_iff_right_of_lt_one₀ h0 h3]
  rw [key u hK hK1 hε, key u' hK' algebraMapInProof_176 hε']

theorem mvPolynomialMemS_4 {K F : Type*} [Field K] [Field F] [Algebra K F] (S : IntermediateField K F)
    (X : Fin 3 → F) (hX : ∀ i, X i ∈ S) (P : MvPolynomial (Fin 3) K) :
    MvPolynomial.aeval X P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C s => rw [MvPolynomial.aeval_C]; exact S.algebraMap_mem s
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hP (hX i)

theorem powBoundInProof_1111 {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F]
    [LinearOrderedCommGroupWithZero Γ₀] (u u' : Valuation F Γ₀)
    (hK : ∀ s : K, u (algebraMap K F s) ≤ 1) (hK' : ∀ s : K, u' (algebraMap K F s) ≤ 1)
    (z η : F) (ε ε' : Γ₀) (hε : ε ≤ 1) (hε' : ε' ≤ 1) (hz : u z ≤ 1) (hz' : u' z ≤ 1)
    (hη : u η ≤ 1) (existsCongr : u' η ≤ 1)
    (hx : ∀ N : ℕ, ∃ y ∈ K⟮z⟯, u (η - y) ≤ ε ^ N ∧ u' (η - y) ≤ ε' ^ N)
    (A : F) (hA : A ∈ Algebra.adjoin K {z, η}) :
    u A ≤ 1 ∧ u' A ≤ 1 ∧ ∀ N : ℕ, ∃ B ∈ K⟮z⟯, u (A - B) ≤ ε ^ N ∧ u' (A - B) ≤ ε' ^ N := by
  induction hA using Algebra.adjoin_induction with
  | mem x hx0 =>
    rcases Set.mem_insert_iff.mp hx0 with rfl | hx0
    · exact ⟨hz, hz', fun N => ⟨x, IntermediateField.mem_adjoin_simple_self K x, by simp, by simp⟩⟩
    · rw [Set.mem_singleton_iff] at hx0
      subst hx0
      exact ⟨hη, existsCongr, hx⟩
  | algebraMap s =>
    exact ⟨hK s, hK' s, fun N => ⟨_, IntermediateField.algebraMap_mem _ s, by simp, by simp⟩⟩
  | add x y _ _ hx hy =>
    refine ⟨(u.map_add _ _).trans (max_le hx.1 hy.1), (u'.map_add _ _).trans (max_le hx.2.1 hy.2.1),
      fun N => ?_⟩
    obtain ⟨B, hB, h1, h2⟩ := hx.2.2 N
    obtain ⟨C, hC, h3, h4⟩ := hy.2.2 N
    refine ⟨B + C, add_mem hB hC, ?_, ?_⟩ <;> rw [add_sub_add_comm]
    · exact (u.map_add _ _).trans (max_le h1 h3)
    · exact (u'.map_add _ _).trans (max_le h2 h4)
  | mul x y _ _ hx hy =>
    refine ⟨?_, ?_, fun N => ?_⟩
    · rw [map_mul]; exact (mul_le_mul' hx.1 hy.1).trans (by rw [mul_one])
    · rw [map_mul]; exact (mul_le_mul' hx.2.1 hy.2.1).trans (by rw [mul_one])
    obtain ⟨B, hB, h1, h2⟩ := hx.2.2 N
    obtain ⟨C, hC, h3, h4⟩ := hy.2.2 N
    have e : x * y - B * C = (x - B) * y + B * (y - C) := by ring
    have hB1 : u B ≤ 1 := by
      have : B = x - (x - B) := by ring
      rw [this]; exact (u.map_sub _ _).trans (max_le hx.1 (h1.trans (pow_le_one₀ zero_le' hε)))
    have hB1' : u' B ≤ 1 := by
      have : B = x - (x - B) := by ring
      rw [this]; exact (u'.map_sub _ _).trans (max_le hx.2.1 (h2.trans (pow_le_one₀ zero_le' hε')))
    refine ⟨B * C, mul_mem hB hC, ?_, ?_⟩ <;> rw [e]
    · refine (u.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · exact (mul_le_mul' h1 hy.1).trans (by rw [mul_one])
      · exact (mul_le_mul' hB1 h3).trans (by rw [one_mul])
    · refine (u'.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · exact (mul_le_mul' h2 hy.2.1).trans (by rw [mul_one])
      · exact (mul_le_mul' hB1' h4).trans (by rw [one_mul])

theorem algebraMapEqOne_14 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} (hvImpl : PlaceImpl (PadicAlgCl p) v) :
    (∀ s : PadicAlgCl p, v (algebraMap _ F s) ≤ 1) ∧
      ∀ s : PadicAlgCl p, s ≠ 0 → v (algebraMap _ F s) = 1 := by
  have h1 : ∀ s : PadicAlgCl p, s ≠ 0 → v (algebraMap _ F s) = 1 := fun s hs =>
    oneIdentity_216 ((Valuation.ne_zero_iff v).mpr ((_root_.map_ne_zero _).mpr hs)) (hvImpl.1 _)
      (hvImpl.2 s)
  refine ⟨fun s => ?_, h1⟩
  by_cases hs : s = 0
  · simp [hs]
  · exact (h1 s hs).le

theorem algebraMapBound_46 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c a : PadicAlgCl p} (ha : subalgebraInProof c a) {v : Valuation F Γ}
    (hK : ∀ s : PadicAlgCl p, v (algebraMap _ F s) ≤ 1)
    (hK1 : ∀ s : PadicAlgCl p, s ≠ 0 → v (algebraMap _ F s) = 1)
    (hε : v (z - algebraMap _ F a) < 1) :
    v z ≤ 1 ∧ v (algebraMap _ F c / z) ≤ 1 ∧
      v (algebraMap _ F c / z - algebraMap _ F (c / a)) ≤ v (z - algebraMap _ F a) := by
  have hz : v z ≤ 1 := by
    have : z = (z - algebraMap _ F a) + algebraMap _ F a := by ring
    rw [this]; exact (v.map_add _ _).trans (max_le hε.le (hK a))
  by_cases hc : c = 0
  · simp [hc, hz]
  have ha0 : a ≠ 0 := by
    rintro rfl
    rcases ha.2 with h | h
    · exact hc h
    · simp at h; exact absurd h (not_lt.mpr (norm_nonneg c))
  have ha1Impl := hK1 a ha0
  have hz1Impl : v z = 1 := by
    have : z = algebraMap _ F a + (z - algebraMap _ F a) := by ring
    rw [this, v.map_add_eq_of_lt_left (by rw [ha1Impl]; exact hε), ha1Impl]
  have hz0Impl : z ≠ 0 := by intro h; rw [h, map_zero] at hz1Impl; exact zero_ne_one hz1Impl
  have hAlgebraMapNeRoot : algebraMap (PadicAlgCl p) F a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  refine ⟨hz, by rw [map_div₀, hK1 c hc, hz1Impl, div_one], ?_⟩
  have e : algebraMap _ F c / z - algebraMap _ F (c / a) =
      algebraMap _ F c * (-(z - algebraMap _ F a)) / (z * algebraMap _ F a) := by
    rw [map_div₀]; field_simp; ring
  rw [e, map_div₀, map_mul, map_mul, Valuation.map_neg, hK1 c hc, hz1Impl, ha1Impl]
  simp

theorem mvPolynomialIdentity_335 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {a : PadicAlgCl p} (ha : subalgebraInProof c a) {v : Valuation F Γ}
    (hK : ∀ s : PadicAlgCl p, v (algebraMap _ F s) ≤ 1)
    (hK1 : ∀ s : PadicAlgCl p, s ≠ 0 → v (algebraMap _ F s) = 1)
    (hε : v (z - algebraMap _ F a) < 1) {s : PadicAlgCl p} (hs : v (η - algebraMap _ F s) < 1) :
    v η ≤ 1 ∧ s = MvPolynomial.eval ![a, c / a, s] Φ := by
  obtain ⟨hz, hw, hwb⟩ := algebraMapBound_46 ha hK hK1 hε
  have hη : v η ≤ 1 := by
    have : η = (η - algebraMap _ F s) + algebraMap _ F s := by ring
    rw [this]; exact (v.map_add _ _).trans (max_le hs.le (hK s))
  refine ⟨hη, ?_⟩
  have hm : max (v (z - algebraMap _ F a)) (v (η - algebraMap _ F s)) < 1 := max_lt hε hs
  have hl := (mvPolynomialBound_45 v hK ![z, algebraMap _ F c / z, η]
    (fun i => algebraMap _ F (![a, c / a, s] i))
    (by intro i; fin_cases i; exacts [hz, hw, hη]) (fun i => hK _)
    (max (v (z - algebraMap _ F a)) (v (η - algebraMap _ F s)))
    (by
      intro i; fin_cases i
      exacts [le_max_left _ _, hwb.trans (le_max_left _ _), le_max_right _ _])
    Φ).2.2
  rw [mvPolynomialEqAlgebraMap_40, ← hE.root] at hl
  by_contra hNeInProof
  have h1 := hK1 _ (sub_ne_zero.mpr hNeInProof)
  have e : algebraMap (PadicAlgCl p) F (s - MvPolynomial.eval ![a, c / a, s] Φ) =
      -(η - algebraMap _ F s) + (η - algebraMap _ F (MvPolynomial.eval ![a, c / a, s] Φ)) := by
    rw [map_sub]; ring
  rw [e] at h1
  have := (v.map_add _ _).trans (max_le (by rw [v.map_neg]; exact le_max_right _ _) hl)
  rw [h1] at this
  exact absurd (this.trans_lt hm) (lt_irrefl 1)

theorem iffMapEqOfSubLtMapSubSwap {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {A Q B C : F} (hQ : Q ≠ 0) (h1 : v (A - B) < v Q) (h2 : v (Q - C) < v Q) :
    v (A / Q) ≤ 1 ↔ v (B / C) ≤ 1 := by
  have hC : v C = v Q := v.map_eq_of_sub_lt (by rw [v.map_sub_swap]; exact h2)
  have hpos : 0 < v Q := (Valuation.pos_iff v).mpr hQ
  rw [map_div₀, map_div₀, div_le_one₀ hpos, hC, div_le_one₀ hpos]
  constructor
  · intro h
    have : B = A - (A - B) := by ring
    rw [this]; exact (v.map_sub _ _).trans (max_le h h1.le)
  · intro h
    have : A = B + (A - B) := by ring
    rw [this]; exact (v.map_add _ _).trans (max_le h h1.le)

theorem iffHKHu {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {a : PadicAlgCl p} (ha : subalgebraInProof c a) {u u' : Valuation F Γ}
    (hu : PlaceImpl (PadicAlgCl p) u) (h1 : u (z - algebraMap _ F a) < 1) {t : PadicAlgCl p} (ht : ‖t‖ < 1)
    (h2 : u (η - algebraMap _ F t) < 1) (hu' : PlacePadicAlgClCondition z η a u') : ∀ g, u g ≤ 1 ↔ u' g ≤ 1 := by
  obtain ⟨hK, hK1⟩ := algebraMapEqOne_14 hu
  obtain ⟨hK', algebraMapInProof_176⟩ := algebraMapEqOne_14 hu'.1
  have hε' : u' (z - algebraMap _ F a) < 1 := oneStrictBound_117 (hu'.1.1 _) hu'.2.1
  obtain ⟨t', hHu_11, hHu_12⟩ := hu'.2.2
  have hπ : z - algebraMap _ F a ≠ 0 := by
    intro h
    exact hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  obtain ⟨hz, hw, hwb⟩ := algebraMapBound_46 ha hK hK1 h1
  obtain ⟨hz', hw', hAevalIdentity_87⟩ := algebraMapBound_46 ha hK' algebraMapInProof_176 hε'
  obtain ⟨hη, rtImpl⟩ := mvPolynomialIdentity_335 hE ha hK hK1 h1 h2
  obtain ⟨existsCongr, valuePosCastPosEq⟩ := mvPolynomialIdentity_335 hE ha hK' algebraMapInProof_176 hε' hHu_12
  have hb : ‖c / a‖ < 1 := by
    rcases ha.2 with h | h
    · simp [h]
    · have hpos : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg c) h
      rw [norm_div, div_lt_one hpos]; exact h
  have httImpl : t = t' := tIdentity_43 Φ hE.int hE.one ha.1 hb ht hHu_11 rtImpl valuePosCastPosEq
  subst httImpl
  have hd : 1 - MvPolynomial.eval ![a, c / a, t] (MvPolynomial.pderiv 2 Φ) ≠ 0 := by
    intro h
    have := mvPolynomialLtOne_10 Φ hE.int hE.one ha.1 hb ht
    rw [← sub_eq_zero.mp h, norm_one] at this
    exact lt_irrefl 1 this
  obtain ⟨x, hx0, hxs⟩ : ∃ x : ℕ → F, x 0 = algebraMap _ F t ∧ ∀ k, x (k + 1) =
      x k - (x k - MvPolynomial.aeval ![z, algebraMap _ F c / z, x k] Φ) /
        algebraMap _ F (1 - MvPolynomial.eval ![a, c / a, t] (MvPolynomial.pderiv 2 Φ)) :=
    ⟨fun n => Nat.rec (algebraMap _ F t) (fun _ y => y - (y - MvPolynomial.aeval
      ![z, algebraMap _ F c / z, y] Φ) / algebraMap _ F
        (1 - MvPolynomial.eval ![a, c / a, t] (MvPolynomial.pderiv 2 Φ))) n, rfl, fun _ => rfl⟩
  have hN := subLeAlgebraMap u hK hK1 Φ z _ η a (c / a) t hz hw hwb h1 hE.root rtImpl hd h2 x hx0 hxs
  have hN' := subLeAlgebraMap u' hK' algebraMapInProof_176 Φ z _ η a (c / a) t hz' hw' hAevalIdentity_87 hε' hE.root rtImpl hd
    hHu_12 x hx0 hxs
  have hxm : ∀ k, x k ∈ (PadicAlgCl p)⟮z⟯ := by
    intro k
    induction k with
    | zero => rw [hx0]; exact IntermediateField.algebraMap_mem _ t
    | succ k ih =>
      rw [hxs k]
      refine sub_mem ih (div_mem (sub_mem ih (mvPolynomialMemS_4 _ _ ?_ Φ))
        (IntermediateField.algebraMap_mem _ _))
      intro i
      fin_cases i
      · exact IntermediateField.mem_adjoin_simple_self _ z
      · exact div_mem (IntermediateField.algebraMap_mem _ c)
          (IntermediateField.mem_adjoin_simple_self _ z)
      · exact ih
  have hx : ∀ N : ℕ, ∃ y ∈ (PadicAlgCl p)⟮z⟯, u (η - y) ≤ u (z - algebraMap _ F a) ^ N ∧
      u' (η - y) ≤ u' (z - algebraMap _ F a) ^ N := by
    intro N
    refine ⟨x N, hxm N, (hN N).trans ?_, (hN' N).trans ?_⟩
    · rw [pow_succ]; exact (mul_le_mul' le_rfl h1.le).trans (by rw [mul_one])
    · rw [pow_succ]; exact (mul_le_mul' le_rfl hε'.le).trans (by rw [mul_one])
  intro g
  have hg : g ∈ (PadicAlgCl p)⟮z, η⟯ := by rw [hE.gen]; exact IntermediateField.mem_top
  obtain ⟨A, hA, Q, hQ, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hg
  by_cases hAevalGtElim : Q = 0
  · simp [hAevalGtElim]
  have hPowBoundIdentity_20 := powBoundInProof_1111 u u' hK hK' z η _ _ h1.le hε'.le hz hz' hη existsCongr hx A hA
  have hPowBoundIdentity_25 := powBoundInProof_1111 u u' hK hK' z η _ _ h1.le hε'.le hz hz' hη existsCongr hx Q hQ
  obtain ⟨submoduleMatrix, hN1⟩ := powStrictBound_89 (hu.1 _) (hu.1 Q) ((Valuation.ne_zero_iff u).mpr hAevalGtElim) h1
  obtain ⟨N2, hN2⟩ :=
    powStrictBound_89 (hu'.1.1 _) (hu'.1.1 Q) ((Valuation.ne_zero_iff u').mpr hAevalGtElim) hε'
  have hM1 : u (z - algebraMap _ F a) ^ (submoduleMatrix + N2) < u Q :=
    lt_of_le_of_lt (pow_le_pow_of_le_one zero_le' h1.le (Nat.le_add_right _ _)) hN1
  have hM2 : u' (z - algebraMap _ F a) ^ (submoduleMatrix + N2) < u' Q :=
    lt_of_le_of_lt (pow_le_pow_of_le_one zero_le' hε'.le (Nat.le_add_left _ _)) hN2
  obtain ⟨fMemTop, hBA, a1, a2⟩ := hPowBoundIdentity_20.2.2 (submoduleMatrix + N2)
  obtain ⟨basisDim, hIsCoprimeEqOfMulLeftRight, q1Impl, q2Impl⟩ := hPowBoundIdentity_25.2.2 (submoduleMatrix + N2)
  rw [iffMapEqOfSubLtMapSubSwap u hAevalGtElim (a1.trans_lt hM1) (q1Impl.trans_lt hM1),
    iffMapEqOfSubLtMapSubSwap u' hAevalGtElim (a2.trans_lt hM2) (q2Impl.trans_lt hM2)]
  exact iffIntermediateFieldMemAdjoinSimple_2 u u' hK hK1 hK' algebraMapInProof_176 z a hπ h1 hε' _ (div_mem hBA hIsCoprimeEqOfMulLeftRight)

theorem multiplicativeIdentity_40 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [logLeNatAbs, primrecSucc]

theorem primrecSuccEqZero_134 : primrecSucc (1 : Γ) = 0 := by
  simp [primrecSucc]
  rfl

theorem oneIdentity_387 (γ : Γ) (h : γ ≠ 0) (h1 : logLeNatAbs γ = 0) (h2 : primrecSucc γ = 0) : γ = 1 := by
  rw [multiplicativeIdentity_40 γ h, h1, h2]
  rfl

theorem oneStrictBound_84 (γ : Γ) (h1 : logLeNatAbs γ = 0) (h2 : 0 < primrecSucc γ) : γ < 1 := by
  have h : γ ≠ 0 := by
    rintro rfl
    simp [primrecSucc] at h2
  rw [multiplicativeIdentity_40 γ h, h1, ← WithZero.coe_one, WithZero.coe_lt_coe]
  show toLex ((0 : ℝ), -primrecSucc γ) < toLex ((0 : ℝ), (0 : ℤ))
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, by omega⟩)

theorem mulLtOne_5 {a b : Γ} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb

theorem mulLtOne_25 {a b : Γ} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right' hb) ha

theorem algebraMapEqOne_27 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u)
    {t : PadicAlgCl p} (ht : t ≠ 0) : u (algebraMap _ F t) = 1 :=
  oneIdentity_387 _ ((Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero _).2 ht)) (hu.1 _) (hu.2 t)

theorem algebraMapLeOne_43 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u)
    (t : PadicAlgCl p) : u (algebraMap _ F t) ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht]
  · exact (algebraMapEqOne_27 hu ht).le

theorem oneBound_299 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {x : F}
    {x0 : PadicAlgCl p} (h : u (x - algebraMap _ F x0) < 1) : u x ≤ 1 := by
  have := Valuation.map_add u (x - algebraMap _ F x0) (algebraMap _ F x0)
  rw [sub_add_cancel] at this
  exact this.trans (max_le h.le (algebraMapLeOne_43 hu x0))

theorem algebraMapLtOne_15 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {x y : F}
    {x0 y0Impl : PadicAlgCl p} (hx : u (x - algebraMap _ F x0) < 1)
    (hy : u (y - algebraMap _ F y0Impl) < 1) : u (x * y - algebraMap _ F (x0 * y0Impl)) < 1 := by
  have e : x * y - algebraMap _ F (x0 * y0Impl) =
      x * (y - algebraMap _ F y0Impl) + (x - algebraMap _ F x0) * algebraMap _ F y0Impl := by
    rw [map_mul]
    ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact mulLtOne_5 (oneBound_299 hu hx) hy
  · rw [map_mul]
    exact mulLtOne_25 hx (algebraMapLeOne_43 hu y0Impl)

theorem algebraMapLtOne_54 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {x : F}
    {x0 : PadicAlgCl p} (hx : u (x - algebraMap _ F x0) < 1) (n : ℕ) :
    u (x ^ n - algebraMap _ F (x0 ^ n)) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact algebraMapLtOne_15 hu ih hx

theorem sumLtOne_18 {p : ℕ} [Fact p.Prime] {α : Type} (s : Finset α)
    (f : α → PadicAlgCl p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      (h _ (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem oneBound_486 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a : PadicAlgCl p} {u : Valuation F Γ}
    (hu : PlacePadicAlgClCondition z η a u) : ∀ x ∈ Algebra.adjoin (PadicAlgCl p) {z, η}, u x ≤ 1 := by
  have hz : u z ≤ 1 := oneBound_299 hu.1 (oneStrictBound_84 _ (hu.1.1 _) (by rw [hu.2.1]; norm_num))
  obtain ⟨t, -, ht⟩ := hu.2.2
  have hη : u η ≤ 1 := oneBound_299 hu.1 ht
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact hz
    · exact hη
  | algebraMap r => exact algebraMapLeOne_43 hu.1 r
  | add x y _ _ hx hy => exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_le_one' hx hy

theorem oneBound_341 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a : PadicAlgCl p} {u : Valuation F Γ}
    (hu : PlacePadicAlgClCondition z η a u) (q : (PadicAlgCl p)[X]) (hq : q.eval a ≠ 0) (h : F)
    (hh : u (aeval z q * h) ≤ 1) : u h ≤ 1 := by
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := q)
  have h1 : aeval z q - algebraMap _ F (q.eval a) = (z - algebraMap _ F a) * aeval z s := by
    have := congrArg (aeval z) hs
    simpa [map_sub, map_mul] using this
  have hLogLeR_2 : z ∈ Algebra.adjoin (PadicAlgCl p) {z, η} :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  have h2 : u (aeval z s) ≤ 1 := by
    refine oneBound_486 hu _ ?_
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (aeval_mem_adjoin_singleton _ z)
  have h3 : u (aeval z q) = 1 := by
    have h4 : u (aeval z q - algebraMap _ F (q.eval a)) < u (algebraMap _ F (q.eval a)) := by
      rw [h1, algebraMapEqOne_27 hu.1 hq, map_mul]
      exact mulLtOne_25
        (oneStrictBound_84 _ (hu.1.1 _) (by rw [hu.2.1]; norm_num)) h2
    rw [Valuation.map_eq_of_sub_lt _ h4, algebraMapEqOne_27 hu.1 hq]
  rwa [map_mul, h3, one_mul] at hh

theorem qNeAeval_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} (hint : IsIntegral (PadicAlgCl p)⟮z⟯ η)
    (hgen : (PadicAlgCl p)⟮z, η⟯ = ⊤) (h : F) : ∃ q : (PadicAlgCl p)[X], q ≠ 0 ∧
      aeval z q * h ∈ Algebra.adjoin (PadicAlgCl p) {z, η} := by
  let R := Algebra.adjoin (PadicAlgCl p) {z, η}
  have hSpanIdentity_5 : η ∈ R := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have fMembership : ∀ q : (PadicAlgCl p)[X], aeval z q ∈ R := fun q =>
    Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (aeval_mem_adjoin_singleton _ z)
  let S : Subalgebra (PadicAlgCl p)⟮z⟯ F :=
    { carrier := {h | ∃ q : (PadicAlgCl p)[X], q ≠ 0 ∧ aeval z q * h ∈ R}
      mul_mem' := by
        rintro x y ⟨q1Impl, h1, hx⟩ ⟨q2Impl, h2, hy⟩
        refine ⟨q1Impl * q2Impl, mul_ne_zero h1 h2, ?_⟩
        rw [map_mul]
        convert R.mul_mem hx hy using 1
        ring
      add_mem' := by
        rintro x y ⟨q1Impl, h1, hx⟩ ⟨q2Impl, h2, hy⟩
        refine ⟨q1Impl * q2Impl, mul_ne_zero h1 h2, ?_⟩
        have := R.add_mem (R.mul_mem (fMembership q2Impl) hx) (R.mul_mem (fMembership q1Impl) hy)
        rw [map_mul]
        convert this using 1
        ring
      algebraMap_mem' := by
        intro r
        obtain ⟨P, Q, hr⟩ := (mem_adjoin_simple_iff (PadicAlgCl p) (r : F)).1 r.2
        by_cases hQ : aeval z Q = 0
        · refine ⟨1, one_ne_zero, ?_⟩
          have : algebraMap (PadicAlgCl p)⟮z⟯ F r = 0 := by
            rw [IntermediateField.algebraMap_apply, hr, hQ, div_zero]
          rw [this, mul_zero]
          exact R.zero_mem
        · refine ⟨Q, fun h0 => hQ (by rw [h0, map_zero]), ?_⟩
          rw [IntermediateField.algebraMap_apply, hr, mul_div_cancel₀ _ hQ]
          exact fMembership P }
  have hS : Algebra.adjoin (PadicAlgCl p)⟮z⟯ {η} ≤ S :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨1, one_ne_zero, by simpa using hSpanIdentity_5⟩)
  have htop : (PadicAlgCl p)⟮z⟯⟮η⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := PadicAlgCl p), adjoin_simple_adjoin_simple, hgen]
  have hmem : h ∈ (PadicAlgCl p)⟮z⟯⟮η⟯ := by
    rw [htop]
    trivial
  rw [← IntermediateField.mem_toSubalgebra,
    adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic] at hmem
  exact hS hmem

theorem mvPolynomialEqSupport_19 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z w : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (X - MvPolynomial.aeval ![C z, C w, X] Φ : F[X]).coeff 1 = 1 - ∑ d ∈ Φ.support,
      if 1 = d 2 then algebraMap _ F (Φ.coeff d) * z ^ d 0 * w ^ d 1 else 0 := by
  rw [coeff_sub, coeff_X_one, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finsetSum_coeff]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Polynomial.algebraMap_apply]
  rw [← C_pow, ← C_pow, ← C_mul, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  simp only [mul_assoc]

theorem isIntegralPadicAlgCl {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {a : PadicAlgCl p}
    {u : Valuation F Γ} (hu : PlacePadicAlgClCondition z η a u) (ha : a ≠ 0) (ha1Impl : ‖a‖ < 1)
    (hc : ‖c‖ < ‖a‖) : IsIntegral (PadicAlgCl p)⟮z⟯ η := by
  have hza : u (z - algebraMap _ F a) < 1 :=
    oneStrictBound_84 _ (hu.1.1 _) (by rw [hu.2.1]; norm_num)
  have hz1Impl : u z = 1 := by
    have h4 : u (z - algebraMap _ F a) < u (algebraMap _ F a) := by
      rwa [algebraMapEqOne_27 hu.1 ha]
    rw [Valuation.map_eq_of_sub_lt _ h4, algebraMapEqOne_27 hu.1 ha]
  have hz0Impl : z ≠ 0 := by
    rintro rfl
    simp at hz1Impl
  have ha0 : algebraMap _ F a ≠ 0 := (_root_.map_ne_zero _).2 ha
  have hw : u (algebraMap _ F c / z - algebraMap _ F (c / a)) < 1 := by
    have e : algebraMap _ F c / z - algebraMap _ F (c / a) =
        algebraMap _ F c * (algebraMap _ F a - z) * (z * algebraMap _ F a)⁻¹ := by
      rw [map_div₀]
      field_simp
    rw [e, map_mul, map_mul, map_inv₀, map_mul, hz1Impl, algebraMapEqOne_27 hu.1 ha, one_mul,
      inv_one, mul_one, Valuation.map_sub_swap]
    exact mulLtOne_5 (algebraMapLeOne_43 hu.1 c) hza
  have hca : ‖c / a‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 ha)]
    exact hc
  set e : PadicAlgCl p := ∑ d ∈ Φ.support,
    if 1 = d 2 then Φ.coeff d * a ^ d 0 * (c / a) ^ d 1 else 0 with he
  have hnorm : ‖e‖ < 1 := by
    refine sumLtOne_18 _ _ fun d _ => ?_
    split_ifs with h2
    · rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
      · rcases Nat.eq_zero_or_pos (d 1) with h1 | h1
        · have hd : d = Finsupp.single 2 1 := by
            ext i
            fin_cases i <;> simp [h0, h1, ← h2]
          rw [h0, h1, pow_zero, pow_zero, mul_one, mul_one, hd]
          exact hE.one
        · rw [norm_mul, norm_mul, norm_pow, norm_pow]
          have h5 := hE.int d
          have h6Impl : ‖a‖ ^ d 0 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha1Impl.le
          have h7 : ‖c / a‖ ^ d 1 < 1 := pow_lt_one₀ (norm_nonneg _) hca (by omega)
          calc _ ≤ 1 * 1 * ‖c / a‖ ^ d 1 := by gcongr
            _ < 1 := by simpa using h7
      · rw [norm_mul, norm_mul, norm_pow, norm_pow]
        have h5 := hE.int d
        have h6Impl : ‖a‖ ^ d 0 < 1 := pow_lt_one₀ (norm_nonneg _) ha1Impl (by omega)
        have h7 : ‖c / a‖ ^ d 1 ≤ 1 := pow_le_one₀ (norm_nonneg _) hca.le
        calc _ ≤ 1 * ‖a‖ ^ d 0 * 1 := by gcongr
          _ < 1 := by simpa using h6Impl
    · simp
  have aevalInProof_80 : u ((∑ d ∈ Φ.support, if 1 = d 2 then algebraMap _ F (Φ.coeff d) * z ^ d 0 *
      (algebraMap _ F c / z) ^ d 1 else 0) - algebraMap _ F e) < 1 := by
    rw [he, map_sum, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt u one_ne_zero fun d _ => ?_
    split_ifs
    · refine algebraMapLtOne_15 hu.1 (algebraMapLtOne_15 hu.1 ?_ (algebraMapLtOne_54 hu.1 hza _))
        (algebraMapLtOne_54 hu.1 hw _)
      simp
    · simp
  have hNeInProof : (X - MvPolynomial.aeval ![C z, C (algebraMap _ F c / z), X] Φ : F[X]).coeff 1 ≠ 0 := by
    rw [mvPolynomialEqSupport_19, sub_ne_zero]
    intro h1
    rw [← h1] at aevalInProof_80
    have h2 : (1 : PadicAlgCl p) - e ≠ 0 := by
      intro h3
      rw [sub_eq_zero] at h3
      rw [← h3, norm_one] at hnorm
      exact lt_irrefl _ hnorm
    have h3 := algebraMapEqOne_27 hu.1 h2
    rw [map_sub, map_one] at h3
    rw [h3] at aevalInProof_80
    exact lt_irrefl _ aevalInProof_80
  have hpos : 0 < finrank (PadicAlgCl p)⟮z⟯ F := by
    rw [← hE.least]
    exact Nat.lt_of_lt_of_le one_pos (le_natDegree_of_ne_zero hNeInProof)
  have := Module.finite_of_finrank_pos hpos
  exact IsIntegral.of_finite _ _

theorem subalgebraDistinct_10 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    {u : PadicAlgCl p → Valuation F Γ} (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a)) (g : F) (hg : g ≠ 0) :
    {a | subalgebraInProof c a ∧ primrecSucc (u a g) ≠ 0}.Finite := by
  obtain ⟨a0, ha0⟩ := existsFlatVleft hE.thin
  have hc : ‖c‖ < ‖a0‖ := by simpa using ha0.2.2.2
  have hIn : subalgebraInProof c a0 := ⟨ha0.2.2.1, Or.inr hc⟩
  have hint := isIntegralPadicAlgCl hE (hu a0 hIn) ha0.2.1 ha0.2.2.1 hc
  obtain ⟨q1Impl, hq1Impl, h1⟩ := qNeAeval_2 hint hE.gen g
  obtain ⟨q2Impl, hq2Impl, h2⟩ := qNeAeval_2 hint hE.gen g⁻¹
  refine ((Polynomial.finite_setOfPred_isRoot hq1Impl).union
    (Polynomial.finite_setOfPred_isRoot hq2Impl)).subset ?_
  rintro a ⟨ha, hNeInProof⟩
  by_contra hmem
  simp only [Set.mem_union, Set.mem_ofPred_eq, IsRoot.def, not_or] at hmem
  apply hNeInProof
  have hg1 := oneBound_341 (hu a ha) q1Impl hmem.1 g (oneBound_486 (hu a ha) _ h1)
  have hg2 := oneBound_341 (hu a ha) q2Impl hmem.2 g⁻¹ (oneBound_486 (hu a ha) _ h2)
  have h3 : u a g = 1 := by
    refine le_antisymm hg1 ?_
    by_contra h4
    rw [not_le] at h4
    have h5 := mulLtOne_25 h4 hg2
    rw [← map_mul, mul_inv_cancel₀ hg, map_one] at h5
    exact lt_irrefl _ h5
  rw [h3]
  exact primrecSuccEqZero_134

theorem iffWithZeroNeZeroIffExists {γ : Γ} (h0 : γ ≠ 0) (subgroupZMod_3 : primrecSucc γ = 0) : γ < 1 ↔ logLeNatAbs γ < 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [logLeNatAbs]
  have ho : primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [primrecSucc]
  rw [ho, neg_eq_zero] at subgroupZMod_3
  rw [hl, WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  simp [subgroupZMod_3]

theorem oneIdentity_341 {γ : Γ} (h0 : γ ≠ 0) (hlg : logLeNatAbs γ = 0) (subgroupZMod_3 : primrecSucc γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [logLeNatAbs]
  have ho : primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [primrecSucc]
  rw [hl] at hlg
  rw [ho, neg_eq_zero] at subgroupZMod_3
  have : Multiplicative.toAdd x = 0 := by
    apply ofLex.injective
    exact Prod.ext (by simpa using hlg) (by simpa using subgroupZMod_3)
  rw [← WithZero.coe_one]
  congr 1

theorem oneStrictBound_94 {γ : Γ} (h0 : γ ≠ 0) (hlg : logLeNatAbs γ = 0) (subgroupZMod_3 : 0 < primrecSucc γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [logLeNatAbs]
  have ho : primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [primrecSucc]
  rw [hl] at hlg
  rw [ho] at subgroupZMod_3
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  right
  exact ⟨by simpa using hlg, by simp; omega⟩

theorem primrecSuccEqZero_10 : primrecSucc (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  simp [primrecSucc]
  rfl

namespace normLtAlgebraMap_3

def PadicAlgClMaxCondition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z : F) (c : PadicAlgCl p) (v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ) (r1 r2 : ℝ)
    (x : F) : Prop :=
  ∀ ε : PadicAlgCl p, ε ≠ 0 → ∃ L : (PadicAlgCl p)[X], ∃ m : ℕ, (r1 = 0 → m = 0) ∧
    ∀ a ρ, IntegralIdentityLogCondition c a ρ → r1 ≤ max ‖a‖ ‖ρ‖ → max ‖a‖ ‖ρ‖ ≤ r2 →
      v a ρ (x - aeval z L / z ^ m) ≤ v a ρ (algebraMap _ F ε)

theorem mvPolynomialIdentity_575 {K : Type} [Field K] (q : Fin 3 → K)
    (P : MvPolynomial (Fin 3) K) : ∃ A : Fin 3 → MvPolynomial (Fin 3) K,
      P - MvPolynomial.C (MvPolynomial.eval q P) =
        ∑ i, (MvPolynomial.X i - MvPolynomial.C (q i)) * A i ∧
      MvPolynomial.eval q (A 2) = MvPolynomial.eval q (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨A, hA, hA2⟩ := hP
    obtain ⟨B, hB, hB2⟩ := hQ
    refine ⟨A + B, ?_, ?_⟩
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add]
      linear_combination hA + hB
    · simp [hA2, hB2]
  | mul_X P n hP =>
    obtain ⟨A, hA, hA2⟩ := hP
    refine ⟨fun i => A i * MvPolynomial.X n +
      if i = n then MvPolynomial.C (MvPolynomial.eval q P) else 0, ?_, ?_⟩
    · simp only [Fin.sum_univ_three] at hA ⊢
      fin_cases n <;> simp <;> linear_combination (MvPolynomial.X _) * hA
    · fin_cases n <;> simp [hA2, MvPolynomial.pderiv_X] <;> ring

theorem mvPolynomialLeOne_25 {K F : Type} [Field K] [Field F] [Algebra K F] (u : Valuation F Γ)
    (hK : ∀ k : K, u (algebraMap K F k) ≤ 1) (ev : Fin 3 → F) (logHeightLeFinrank : ∀ i, u (ev i) ≤ 1)
    (P : MvPolynomial (Fin 3) K) : u (MvPolynomial.aeval ev P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hK a
  | add P Q hP hQ =>
    rw [map_add]
    exact u.map_add_le hP hQ
  | mul_X P n hP =>
    rw [map_mul, MvPolynomial.aeval_X, map_mul]
    exact mul_le_one' hP (logHeightLeFinrank n)

theorem mvPolynomialLtOne_2 {K F : Type} [Field K] [Field F] [Algebra K F] (u : Valuation F Γ)
    (hK : ∀ k : K, u (algebraMap K F k) ≤ 1) (ev : Fin 3 → F) (logHeightLeFinrank : ∀ i, u (ev i) ≤ 1)
    (pt : Fin 3 → K) (hptImpl : ∀ i, u (ev i - algebraMap K F (pt i)) < 1)
    (P : MvPolynomial (Fin 3) K) :
    u (MvPolynomial.aeval ev P - algebraMap K F (MvPolynomial.eval pt P)) < 1 := by
  obtain ⟨A, hA, -⟩ := mvPolynomialIdentity_575 pt P
  have h := congrArg (MvPolynomial.aeval ev) hA
  simp only [map_sub, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h
  rw [h, Fin.sum_univ_three]
  have hi : ∀ i, u ((ev i - algebraMap K F (pt i)) * MvPolynomial.aeval ev (A i)) < 1 := by
    intro i
    calc u ((ev i - algebraMap K F (pt i)) * MvPolynomial.aeval ev (A i))
        = u (ev i - algebraMap K F (pt i)) * u (MvPolynomial.aeval ev (A i)) := map_mul _ _ _
      _ ≤ u (ev i - algebraMap K F (pt i)) :=
          mul_le_of_le_one_right' (mvPolynomialLeOne_25 u hK ev logHeightLeFinrank (A i))
      _ < 1 := hptImpl i
  exact u.map_add_lt (u.map_add_lt (hi 0) (hi 1)) (hi 2)

theorem algebraMapEqOne_42 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) {k : K} (hk : k ≠ 0) : u (algebraMap K F k) = 1 :=
  oneIdentity_341 ((Valuation.ne_zero_iff u).mpr ((_root_.map_ne_zero _).mpr hk)) (hu.1 _) (hu.2 k)

theorem primrecSuccNonneg_18 {γ : Γ} (h0 : γ ≠ 0) (hlg : logLeNatAbs γ = 0) (h1 : γ ≤ 1) :
    0 ≤ primrecSucc γ := by
  by_contra hneg
  have hNeInProof : γ ≠ 1 := by
    rintro rfl
    rw [primrecSuccEqZero_10] at hneg
    exact hneg le_rfl
  have hlt : γ < 1 := lt_of_le_of_ne h1 hNeInProof
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [logLeNatAbs]
  have ho : primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [primrecSucc]
  rw [hl] at hlg
  rw [ho] at hneg
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff] at hlt
  rcases hlt with h | ⟨_, h⟩
  · simp [hlg] at h
  · simp at h
    omega

theorem primrecSuccIdentity_160 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    primrecSucc (γ * δ) = primrecSucc γ + primrecSucc δ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  have hw : ∀ w : Multiplicative (ℝ ×ₗ ℤ), primrecSucc (w : Γ) = -(ofLex (Multiplicative.toAdd w)).2 := by
    intro w
    simp [primrecSucc]
  rw [← WithZero.coe_mul, hw, hw, hw, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem mvPolynomialEqOne_23 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) (ev : Fin 3 → F) (pt : Fin 3 → K)
    (valuationAlgebraMap_5 : ∀ P : MvPolynomial (Fin 3) K,
      u (MvPolynomial.aeval ev P - algebraMap K F (MvPolynomial.eval pt P)) < 1)
    (S : MvPolynomial (Fin 3) K) (hS : MvPolynomial.eval pt S ≠ 0) :
    u (MvPolynomial.aeval ev S) = 1 := by
  have h1 := algebraMapEqOne_42 (F := F) hu hS
  rw [← h1]
  apply u.map_eq_of_sub_lt
  rw [h1]
  exact valuationAlgebraMap_5 S

theorem mvPolynomialDistinct_21 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) (ev : Fin 3 → F) (pt : Fin 3 → K)
    (h0 : primrecSucc (u (ev 0 - algebraMap K F (pt 0))) = 1)
    (hle : ∀ P : MvPolynomial (Fin 3) K, u (MvPolynomial.aeval ev P) ≤ 1)
    (valuationAlgebraMap_5 : ∀ P : MvPolynomial (Fin 3) K,
      u (MvPolynomial.aeval ev P - algebraMap K F (MvPolynomial.eval pt P)) < 1)
    (submonoidInProof : MvPolynomial (Fin 3) K)
    (h1 : ev 1 - algebraMap K F (pt 1) =
      (ev 0 - algebraMap K F (pt 0)) * MvPolynomial.aeval ev submonoidInProof)
    (B G2 : MvPolynomial (Fin 3) K) (hB : MvPolynomial.eval pt B ≠ 0)
    (h2 : (ev 2 - algebraMap K F (pt 2)) * MvPolynomial.aeval ev B =
      (ev 0 - algebraMap K F (pt 0)) * MvPolynomial.aeval ev G2) :
    ∀ N : ℕ, ∀ A : MvPolynomial (Fin 3) K, MvPolynomial.aeval ev A ≠ 0 →
      primrecSucc (u (MvPolynomial.aeval ev A)) = N → ∃ k : ℕ, ∃ P S : MvPolynomial (Fin 3) K,
        MvPolynomial.eval pt P ≠ 0 ∧ MvPolynomial.eval pt S ≠ 0 ∧
        MvPolynomial.aeval ev A * MvPolynomial.aeval ev S =
          (ev 0 - algebraMap K F (pt 0)) ^ k * MvPolynomial.aeval ev P := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro A hA hN
  by_cases hA0Impl : MvPolynomial.eval pt A = 0
  · obtain ⟨D, hD, -⟩ := mvPolynomialIdentity_575 pt A
    rw [hA0Impl, map_zero, sub_zero] at hD
    have hDe := congrArg (MvPolynomial.aeval ev) hD
    simp only [map_add, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Fin.sum_univ_three] at hDe
    have hCe : MvPolynomial.aeval ev A * MvPolynomial.aeval ev B =
        (ev 0 - algebraMap K F (pt 0)) *
          MvPolynomial.aeval ev ((D 0 + submonoidInProof * D 1) * B + G2 * D 2) := by
      simp only [map_add, map_mul]
      rw [hDe, h1]
      linear_combination (MvPolynomial.aeval ev (D 2)) * h2
    have he0 : ev 0 - algebraMap K F (pt 0) ≠ 0 := by
      intro h
      rw [h, map_zero] at h0
      simp [primrecSucc] at h0
    have hBuImpl := mvPolynomialEqOne_23 hu ev pt valuationAlgebraMap_5 B hB
    have hBDistinct : MvPolynomial.aeval ev B ≠ 0 := by
      intro h
      rw [h, map_zero] at hBuImpl
      exact zero_ne_one hBuImpl
    have hCne : MvPolynomial.aeval ev ((D 0 + submonoidInProof * D 1) * B + G2 * D 2) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hCe
      exact mul_ne_zero hA hBDistinct hCe
    have subgroupZMod_3 := congrArg (fun y => primrecSucc (u y)) hCe
    simp only [map_mul] at subgroupZMod_3
    rw [primrecSuccIdentity_160 ((u.ne_zero_iff).mpr hA) ((u.ne_zero_iff).mpr hBDistinct),
      primrecSuccIdentity_160 ((u.ne_zero_iff).mpr he0) ((u.ne_zero_iff).mpr hCne), hBuImpl,
      primrecSuccEqZero_10, h0, hN] at subgroupZMod_3
    have hNeZeroIffIdentity := primrecSuccNonneg_18 ((u.ne_zero_iff).mpr hCne) (hu.1 _) (hle _)
    obtain ⟨k, P, S, hP, hS, hk⟩ := ih (N - 1) (by omega) _ hCne (by omega)
    refine ⟨k + 1, P, S * B, hP, by simp [hS, hB], ?_⟩
    rw [map_mul]
    linear_combination (MvPolynomial.aeval ev S) * hCe + (ev 0 - algebraMap K F (pt 0)) * hk
  · exact ⟨0, A, 1, hA0Impl, by simp, by simp⟩

theorem mvPolynomialLtOne_17 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (honeImpl : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1) :
    ‖MvPolynomial.eval q (MvPolynomial.pderiv 2 Φ)‖ < 1 := by
  obtain ⟨r, hr0, hr1, hPadicAlgCl_29, hrq⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ‖Φ.coeff (Finsupp.single 2 1)‖ ≤ r ∧ ∀ i, ‖q i‖ ≤ r := by
    refine ⟨max ‖Φ.coeff (Finsupp.single 2 1)‖ (max ‖q 0‖ (max ‖q 1‖ ‖q 2‖)),
      by positivity, by simp [honeImpl, hq], le_max_left _ _, ?_⟩
    intro i
    fin_cases i <;> simp
  refine lt_of_le_of_lt ?_ hr1
  rw [MvPolynomial.eval_eq']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr0 fun d _ => ?_
  rw [MvPolynomial.coeff_pderiv, norm_mul, norm_mul, norm_prod]
  have hc : ‖Φ.coeff (d + Finsupp.single 2 1)‖ ≤ 1 := hint _
  have hn : ‖((d 2 : PadicAlgCl p) + 1)‖ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (d 2 + 1)
    push_cast at this
    exact this
  have hpr : ∀ i, ‖q i ^ d i‖ ≤ 1 := fun i => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hq i).le
  by_cases hd : d = 0
  · subst hd
    simpa using hPadicAlgCl_29
  · obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h
      apply hd
      ext j
      by_contra hj
      exact h ⟨j, hj⟩
    have hpi : ‖q i ^ d i‖ ≤ r := by
      rw [norm_pow]
      exact (pow_le_of_le_one (norm_nonneg _) (hq i).le hi).trans (hrq i)
    have hprodImpl : ∏ j, ‖q j ^ d j‖ ≤ r := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact (mul_le_mul hpi (Finset.prod_le_one₀ (fun j _ => norm_nonneg _) fun j _ => hpr j)
        (Finset.prod_nonneg fun j _ => norm_nonneg _) hr0).trans_eq (mul_one r)
    calc _ ≤ 1 * 1 * r := by gcongr
      _ = r := by ring

theorem mvPolynomialDistinct_28 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    {u : PadicAlgCl p → Valuation F Γ} (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a))
    {b t : PadicAlgCl p} (hb : subalgebraInProof c b) (ht : ‖t‖ < 1) (hbt : u b (η - algebraMap _ F t) < 1)
    (x : F) (hx : x ≠ 0) :
    ∃ n : ℤ, ∃ P S : MvPolynomial (Fin 3) (PadicAlgCl p),
      MvPolynomial.eval ![b, c / b, t] P ≠ 0 ∧ MvPolynomial.eval ![b, c / b, t] S ≠ 0 ∧
      x = (z - algebraMap _ F b) ^ n * MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P /
        MvPolynomial.aeval ![z, algebraMap _ F c / z, η] S := by
  obtain ⟨hPl, hPrimrecSuccIdentity_4, -⟩ := hu b hb
  have hconst : ∀ k : PadicAlgCl p, k ≠ 0 → u b (algebraMap _ F k) = 1 :=
    fun k hk => algebraMapEqOne_42 hPl hk
  have hK : ∀ k : PadicAlgCl p, u b (algebraMap _ F k) ≤ 1 := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · rw [hconst k hk]
  have hLtOfLtOfLeIdentity_27 : z - algebraMap _ F b ≠ 0 := by
    intro h
    rw [h, map_zero] at hPrimrecSuccIdentity_4
    simp [primrecSucc] at hPrimrecSuccIdentity_4
  have hzb : u b (z - algebraMap _ F b) < 1 :=
    oneStrictBound_94 ((u b).ne_zero_iff.mpr hLtOfLtOfLeIdentity_27) (hPl.1 _) (by rw [hPrimrecSuccIdentity_4]; norm_num)
  have hz : u b z ≤ 1 := by
    have e : z = algebraMap _ F b + (z - algebraMap _ F b) := by ring
    rw [e]
    exact (u b).map_add_le (hK b) hzb.le
  have hz0Impl : z ≠ 0 := hE.free.ne_zero
  have hcb : c = 0 ∨ b ≠ 0 := by
    rcases hb.2 with h | h
    · exact Or.inl h
    · right
      rintro rfl
      simp at h
      linarith [norm_nonneg c]
  have hcz : u b (algebraMap _ F c / z) ≤ 1 := by
    rcases hcb with hc | hb0Impl
    · simp [hc]
    · have hzu : u b z = 1 := by
        have e := (u b).map_eq_of_sub_lt (x := algebraMap _ F b) (y := z)
          (by rw [hconst b hb0Impl]; exact hzb)
        rw [e, hconst b hb0Impl]
      rw [map_div₀, hzu, div_one]
      exact hK c
  have hη : u b η ≤ 1 := by
    have e : η = algebraMap _ F t + (η - algebraMap _ F t) := by ring
    rw [e]
    exact (u b).map_add_le (hK t) hbt.le
  have hAlgebraMapIdentity_232 : algebraMap _ F c / z - algebraMap _ F (c / b) =
      (z - algebraMap _ F b) * (-(algebraMap _ F c / z) * algebraMap _ F b⁻¹) := by
    rcases hcb with hc | hb0Impl
    · simp [hc]
    · have hb' : algebraMap (PadicAlgCl p) F b ≠ 0 := (_root_.map_ne_zero _).mpr hb0Impl
      rw [map_div₀, map_inv₀]
      field_simp
      ring
  have hX : u b (-(algebraMap _ F c / z) * algebraMap _ F b⁻¹) ≤ 1 := by
    rw [map_mul, Valuation.map_neg]
    exact mul_le_one' hcz (hK _)
  have logHeightLeFinrank : ∀ i, u b (![z, algebraMap _ F c / z, η] i) ≤ 1 := by
    intro i
    fin_cases i
    · simpa using hz
    · simpa using hcz
    · simpa using hη
  have hptImpl : ∀ i, u b (![z, algebraMap _ F c / z, η] i -
      algebraMap _ F (![b, c / b, t] i)) < 1 := by
    intro i
    fin_cases i
    · simpa using hzb
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hAlgebraMapIdentity_232, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hX) hzb
    · simpa using hbt
  have hle := mvPolynomialLeOne_25 (u b) hK _ logHeightLeFinrank
  have valuationAlgebraMap_5 := mvPolynomialLtOne_2 (u b) hK _ logHeightLeFinrank _ hptImpl
  have hMvPolynomialIdentity_64 : MvPolynomial.eval ![b, c / b, t] Φ = t := by
    have h := valuationAlgebraMap_5 Φ
    rw [← hE.root] at h
    by_contra hNeInProof
    have hlt : u b (algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ - t)) < 1 := by
      have e : algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ - t) =
          (η - algebraMap _ F t) + -(η - algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ)) := by
        rw [map_sub]
        ring
      rw [e]
      exact (u b).map_add_lt hbt (by rw [Valuation.map_neg]; exact h)
    rw [hconst _ (sub_ne_zero.mpr hNeInProof)] at hlt
    exact lt_irrefl _ hlt
  have hNormEqBy_46 : ‖c / b‖ < 1 := by
    rcases hb.2 with h | h
    · simp [h]
    · have hNormEqLtOfLeOfLt_2 : 0 < ‖b‖ := lt_of_le_of_lt (norm_nonneg c) h
      rw [norm_div, div_lt_one hNormEqLtOfLeOfLt_2]
      exact h
  obtain ⟨hPadicAlgCl_27, hPadicAlgCl_45, hPadicAlgCl_30⟩ := mvPolynomialIdentity_575 ![b, c / b, t] Φ
  have hβ : ‖MvPolynomial.eval ![b, c / b, t] (hPadicAlgCl_27 2)‖ < 1 := by
    rw [hPadicAlgCl_30]
    refine mvPolynomialLtOne_17 Φ hE.int hE.one _ ?_
    intro i
    fin_cases i
    · simpa using hb.1
    · simpa using hNormEqBy_46
    · simpa using ht
  have hB1 : MvPolynomial.eval ![b, c / b, t] (1 - hPadicAlgCl_27 2) ≠ 0 := by
    intro h
    rw [map_sub, map_one, sub_eq_zero] at h
    rw [← h, norm_one] at hβ
    exact lt_irrefl _ hβ
  have h1Impl : ![z, algebraMap _ F c / z, η] 1 - algebraMap _ F (![b, c / b, t] 1) =
      (![z, algebraMap _ F c / z, η] 0 - algebraMap _ F (![b, c / b, t] 0)) *
        MvPolynomial.aeval ![z, algebraMap _ F c / z, η]
          (-MvPolynomial.X 1 * MvPolynomial.C b⁻¹) := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, map_neg,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    simpa using hAlgebraMapIdentity_232
  have hEuclideanDomainIdentity := congrArg (MvPolynomial.aeval ![z, algebraMap _ F c / z, η]) hPadicAlgCl_45
  simp only [map_add, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    hMvPolynomialIdentity_64, Fin.sum_univ_three, ← hE.root] at hEuclideanDomainIdentity
  have h2' : (![z, algebraMap _ F c / z, η] 2 - algebraMap _ F (![b, c / b, t] 2)) *
      MvPolynomial.aeval ![z, algebraMap _ F c / z, η] (1 - hPadicAlgCl_27 2) =
      (![z, algebraMap _ F c / z, η] 0 - algebraMap _ F (![b, c / b, t] 0)) *
        MvPolynomial.aeval ![z, algebraMap _ F c / z, η]
          (hPadicAlgCl_27 0 + (-MvPolynomial.X 1 * MvPolynomial.C b⁻¹) * hPadicAlgCl_27 1) := by
    rw [map_sub, map_one, map_add, map_mul _ _ (hPadicAlgCl_27 1), mul_add, ← mul_assoc, ← h1Impl]
    simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.tail_cons, Matrix.head_cons] at hEuclideanDomainIdentity ⊢
    linear_combination hEuclideanDomainIdentity
  have key := mvPolynomialDistinct_21 hPl ![z, algebraMap _ F c / z, η] ![b, c / b, t]
    (by simpa using hPrimrecSuccIdentity_4) hle valuationAlgebraMap_5 _ h1Impl _ _ hB1 h2'
  have hx' : x ∈ (PadicAlgCl p)⟮z, η⟯ := by
    rw [hE.gen]
    exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx'
  have hrange : Algebra.adjoin (PadicAlgCl p) {z, η} ≤
      (MvPolynomial.aeval (R := PadicAlgCl p) ![z, algebraMap _ F c / z, η]).range := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    rcases hy with rfl | rfl
    · exact (AlgHom.mem_range _).mpr ⟨MvPolynomial.X 0, by simp⟩
    · exact (AlgHom.mem_range _).mpr ⟨MvPolynomial.X 2, by simp⟩
  obtain ⟨A, rfl⟩ := (AlgHom.mem_range _).mp (hrange hr)
  obtain ⟨B, rfl⟩ := (AlgHom.mem_range _).mp (hrange hs)
  obtain ⟨hA0Impl, hB0⟩ := div_ne_zero_iff.mp hx
  have hnn : ∀ Q : MvPolynomial (Fin 3) (PadicAlgCl p),
      MvPolynomial.aeval ![z, algebraMap _ F c / z, η] Q ≠ 0 →
      primrecSucc (u b (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] Q)) =
        ((primrecSucc (u b (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] Q))).toNat : ℤ) :=
    fun Q hQ => (Int.toNat_of_nonneg
      (primrecSuccNonneg_18 ((u b).ne_zero_iff.mpr hQ) (hPl.1 _) (hle Q))).symm
  obtain ⟨k, colIdentityMemValuationSubring, S1, hP1, hS1, e1⟩ := key _ A hA0Impl (hnn A hA0Impl)
  obtain ⟨j, BinaryPolynomialImpl, S2Impl, hP2, hS2, e2⟩ := key _ B hB0 (hnn B hB0)
  simp only [Matrix.cons_val_zero] at e1 e2
  have hNeInProof : ∀ Q : MvPolynomial (Fin 3) (PadicAlgCl p), MvPolynomial.eval ![b, c / b, t] Q ≠ 0 →
      MvPolynomial.aeval ![z, algebraMap _ F c / z, η] Q ≠ 0 := by
    intro Q hQ h
    have hu1 := mvPolynomialEqOne_23 hPl _ _ valuationAlgebraMap_5 Q hQ
    rw [h, map_zero] at hu1
    exact zero_ne_one hu1
  refine ⟨(k : ℤ) - j, colIdentityMemValuationSubring * S2Impl, S1 * BinaryPolynomialImpl, by simp [hP1, hS2], by simp [hS1, hP2], ?_⟩
  have eA : MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A =
      (z - algebraMap _ F b) ^ k * MvPolynomial.aeval ![z, algebraMap _ F c / z, η] colIdentityMemValuationSubring /
        MvPolynomial.aeval ![z, algebraMap _ F c / z, η] S1 := by
    rw [eq_div_iff (hNeInProof S1 hS1)]
    exact e1
  have eB : MvPolynomial.aeval ![z, algebraMap _ F c / z, η] B =
      (z - algebraMap _ F b) ^ j * MvPolynomial.aeval ![z, algebraMap _ F c / z, η] BinaryPolynomialImpl /
        MvPolynomial.aeval ![z, algebraMap _ F c / z, η] S2Impl := by
    rw [eq_div_iff (hNeInProof S2Impl hS2)]
    exact e2
  have hGoodIdentity := hNeInProof BinaryPolynomialImpl hP2
  have hPadicAlgCl := hNeInProof S1 hS1
  have hPadicAlgCl_4 := hNeInProof S2Impl hS2
  rw [eA, eB, zpow_sub₀ hLtOfLtOfLeIdentity_27, zpow_natCast, zpow_natCast, map_mul, map_mul]
  field_simp

theorem withZeroNeZeroIffExistsLe_7 {γ γ' : Γ} (h0 : γ ≠ 0) (h0Impl : γ' ≠ 0) (subgroupZMod_3 : primrecSucc γ = 0)
    (hPrimrecSuccEqZero_8 : primrecSucc γ' = 0) (h : logLeNatAbs γ ≤ logLeNatAbs γ') : γ ≤ γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0Impl
  have hl : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by simp [logLeNatAbs]
  have ho : primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by simp [primrecSucc]
  have hl' : logLeNatAbs (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by simp [logLeNatAbs]
  have ho' : primrecSucc (y : Γ) = -(ofLex (Multiplicative.toAdd y)).2 := by simp [primrecSucc]
  rw [hl, hl'] at h
  rw [ho, neg_eq_zero] at subgroupZMod_3
  rw [ho', neg_eq_zero] at hPrimrecSuccEqZero_8
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [subgroupZMod_3, hPrimrecSuccEqZero_8]⟩

theorem withZeroNeZeroIffExistsLt_6 {γ γ' : Γ} (h0 : γ ≠ 0) (h0Impl : γ' ≠ 0) (subgroupZMod_3 : primrecSucc γ = 0)
    (hPrimrecSuccEqZero_8 : primrecSucc γ' = 0) (h : logLeNatAbs γ < logLeNatAbs γ') : γ < γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0Impl
  have hl : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by simp [logLeNatAbs]
  have hl' : logLeNatAbs (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by simp [logLeNatAbs]
  rw [hl, hl'] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl h

theorem algebraMapBound_26 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {w : Valuation F Γ} (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0)
    (hlg : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖) {a a' : PadicAlgCl p}
    (h : ‖a‖ ≤ ‖a'‖) : w (algebraMap _ F a) ≤ w (algebraMap _ F a') := by
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero]
    exact zero_le
  have ha' : a' ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact ha (norm_le_zero_iff.mp h)
  apply withZeroNeZeroIffExistsLe_7
  · simpa using ha
  · simpa using ha'
  · exact subgroupZMod_3 _
  · exact subgroupZMod_3 _
  · rw [hlg, hlg]
    exact Real.log_le_log (norm_pos_iff.mpr ha) h

theorem algebraMapStrictBound_21 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {w : Valuation F Γ} (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0)
    (hlg : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖) {a a' : PadicAlgCl p}
    (h : ‖a‖ < ‖a'‖) : w (algebraMap _ F a) < w (algebraMap _ F a') := by
  have ha' : a' ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact absurd h (not_lt.mpr (norm_nonneg a))
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero _).mpr ha'))
  apply withZeroNeZeroIffExistsLt_6
  · simpa using ha
  · simpa using ha'
  · exact subgroupZMod_3 _
  · exact subgroupZMod_3 _
  · rw [hlg, hlg]
    exact Real.log_lt_log (norm_pos_iff.mpr ha) h

theorem powBoundInProof_1699 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {δ : Γ}
    (ha : w a ≤ 1) (hb : w b ≤ 1) (hab : w (a - b) ≤ δ) (k : ℕ) : w (a ^ k - b ^ k) ≤ δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a ^ k * (a - b) + (a ^ k - b ^ k) * b := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul, map_pow]
      calc w a ^ k * w (a - b) ≤ 1 * δ := mul_le_mul' (pow_le_one' ha k) hab
        _ = δ := one_mul δ
    · rw [map_mul]
      calc w (a ^ k - b ^ k) * w b ≤ δ * 1 := mul_le_mul' ih hb
        _ = δ := mul_one δ

theorem powLeMul_44 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {δ μ : Γ}
    (hμ : μ ≤ 1) (ha : w a ≤ μ) (hb : w b ≤ μ) (hab : w (a - b) ≤ δ) (k : ℕ) (hk : 2 ≤ k) :
    w (a ^ k - b ^ k) ≤ μ * δ := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have e : a ^ (j + 2) - b ^ (j + 2) = a ^ (j + 1) * (a - b) + (a ^ (j + 1) - b ^ (j + 1)) * b := by
    ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, map_pow]
    refine mul_le_mul' ?_ hab
    calc w a ^ (j + 1) = w a ^ j * w a := pow_succ _ _
      _ ≤ 1 * μ := mul_le_mul' (pow_le_one' (ha.trans hμ) j) ha
      _ = μ := one_mul μ
  · rw [map_mul, mul_comm]
    exact mul_le_mul' hb (powBoundInProof_1699 w (ha.trans hμ) (hb.trans hμ) hab _)

theorem mvPolynomialEqSupport_25 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (x : Fin 3 → F) (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    MvPolynomial.aeval x P =
      ∑ m ∈ P.support, algebraMap _ F (P.coeff m) * ∏ i, x i ^ m i := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']

theorem prodBound_38 {F : Type} [Field F] (w : Valuation F Γ) {x y : Fin 3 → F} {δ : Γ}
    (hx : ∀ i, w (x i) ≤ 1) (hy : ∀ i, w (y i) ≤ 1) (hxy : ∀ i, w (x i - y i) ≤ δ)
    (m : Fin 3 →₀ ℕ) : w (∏ i, x i ^ m i - ∏ i, y i ^ m i) ≤ δ := by
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have hA : ∀ i, w (x i ^ m i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hx i) _
  have hB : ∀ i, w (y i ^ m i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hy i) _
  have hD : ∀ i, w (x i ^ m i - y i ^ m i) ≤ δ := fun i =>
    powBoundInProof_1699 w (hx i) (hy i) (hxy i) _
  have e : x 0 ^ m 0 * x 1 ^ m 1 * x 2 ^ m 2 - y 0 ^ m 0 * y 1 ^ m 1 * y 2 ^ m 2 =
      (x 0 ^ m 0 - y 0 ^ m 0) * (x 1 ^ m 1 * x 2 ^ m 2) +
        (y 0 ^ m 0 * (x 1 ^ m 1 - y 1 ^ m 1) * x 2 ^ m 2 +
          y 0 ^ m 0 * y 1 ^ m 1 * (x 2 ^ m 2 - y 2 ^ m 2)) := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul]
    calc w (x 0 ^ m 0 - y 0 ^ m 0) * (w (x 1 ^ m 1) * w (x 2 ^ m 2)) ≤ δ * (1 * 1) :=
          mul_le_mul' (hD 0) (mul_le_mul' (hA 1) (hA 2))
      _ = δ := by rw [mul_one, mul_one]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul]
    calc w (y 0 ^ m 0) * w (x 1 ^ m 1 - y 1 ^ m 1) * w (x 2 ^ m 2) ≤ 1 * δ * 1 :=
          mul_le_mul' (mul_le_mul' (hB 0) (hD 1)) (hA 2)
      _ = δ := by rw [mul_one, one_mul]
  · rw [map_mul, map_mul]
    calc w (y 0 ^ m 0) * w (y 1 ^ m 1) * w (x 2 ^ m 2 - y 2 ^ m 2) ≤ 1 * 1 * δ :=
          mul_le_mul' (mul_le_mul' (hB 0) (hB 1)) (hD 2)
      _ = δ := by rw [one_mul, one_mul]

theorem mvPolynomialLeMul_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) {x y : Fin 3 → F} {δ B : Γ}
    (hx : ∀ i, w (x i) ≤ 1) (hy : ∀ i, w (y i) ≤ 1) (hxy : ∀ i, w (x i - y i) ≤ δ)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (hB : ∀ m, w (algebraMap _ F (P.coeff m)) ≤ B) :
    w (MvPolynomial.aeval x P - MvPolynomial.aeval y P) ≤ B * δ := by
  rw [mvPolynomialEqSupport_25, mvPolynomialEqSupport_25, ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro m _
  rw [← mul_sub, map_mul]
  exact mul_le_mul' (hB m) (prodBound_38 w hx hy hxy m)

theorem mNeCoeff {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    ∃ M : PadicAlgCl p, M ≠ 0 ∧ ∀ m, ‖P.coeff m‖ ≤ ‖M‖ := by
  by_cases h : P.support.Nonempty
  · obtain ⟨m0, hm0, hmax⟩ := P.support.exists_max_image (fun m => ‖P.coeff m‖) h
    refine ⟨P.coeff m0, MvPolynomial.mem_support_iff.mp hm0, fun m => ?_⟩
    by_cases hm : m ∈ P.support
    · exact hmax m hm
    · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]
      exact norm_nonneg _
  · refine ⟨1, one_ne_zero, fun m => ?_⟩
    have hm : m ∉ P.support := fun hm => h ⟨m, hm⟩
    rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]
    exact norm_nonneg _

theorem mvPolynomialEqAlgebraMap_28 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (b e t : PadicAlgCl p) (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    MvPolynomial.aeval ![algebraMap _ F b, algebraMap _ F e, algebraMap _ F t] P =
      algebraMap _ F (MvPolynomial.eval ![b, e, t] P) := by
  have h : ![algebraMap _ F b, algebraMap _ F e, algebraMap _ F t] =
      algebraMap (PadicAlgCl p) F ∘ ![b, e, t] := by
    funext i
    fin_cases i <;> rfl
  rw [h, MvPolynomial.aeval_algebraMap_apply]
  congr 1

theorem notLeLeTotalLe {δ μ γ : Γ} (hμ : μ < 1) (h : δ ≤ max (μ * δ) γ) : δ ≤ γ := by
  by_contra hlt
  rw [not_le] at hlt
  rcases le_total (μ * δ) γ with hm | hm
  · rw [max_eq_right hm] at h
    exact absurd h (not_le.mpr hlt)
  · rw [max_eq_left hm] at h
    have hδ : 0 < δ := lt_of_le_of_lt zero_le hlt
    exact absurd h (not_le.mpr (mul_lt_of_lt_one_left hδ hμ))

theorem mvPolynomialLeMul_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) {a0 a1 e e' : F} {μ : Γ} (hμ : μ ≤ 1)
    (h0 : w a0 ≤ μ) (h1 : w a1 ≤ μ) (he : w e ≤ μ) (heImpl : w e' ≤ μ)
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hint : ∀ m, w (algebraMap _ F (Φ.coeff m)) ≤ 1)
    (honeImpl : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ μ) :
    w (MvPolynomial.aeval ![a0, a1, e] Φ - MvPolynomial.aeval ![a0, a1, e'] Φ) ≤
      μ * w (e - e') := by
  rw [mvPolynomialEqSupport_25, mvPolynomialEqSupport_25, ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro m _
  have hpowImpl : ∀ (a : F) (k : ℕ), w a ≤ μ → k ≠ 0 → w (a ^ k) ≤ μ := fun a k ha hk => by
    rw [map_pow]
    exact (pow_le_of_le_one zero_le (ha.trans hμ) hk).trans ha
  have hRangeEqOneLePow : ∀ (a : F) (k : ℕ), w a ≤ μ → w (a ^ k) ≤ 1 := fun a k ha => by
    rw [map_pow]
    exact pow_le_one' (ha.trans hμ) k
  have e1 : algebraMap _ F (Φ.coeff m) * ∏ i, ![a0, a1, e] i ^ m i -
      algebraMap _ F (Φ.coeff m) * ∏ i, ![a0, a1, e'] i ^ m i =
      algebraMap _ F (Φ.coeff m) * (a0 ^ m 0 * a1 ^ m 1) * (e ^ m 2 - e' ^ m 2) := by
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [e1, map_mul, map_mul]
  by_cases h2 : m 2 = 0
  · simp [h2]
  have hd := powBoundInProof_1699 w (he.trans hμ) (heImpl.trans hμ) le_rfl (m 2)
  by_cases h01Impl : m 0 = 0 ∧ m 1 = 0
  · rw [h01Impl.1, h01Impl.2, pow_zero, pow_zero, mul_one, map_one, mul_one]
    by_cases h21 : m 2 = 1
    · have hm : m = Finsupp.single 2 1 := by
        ext i
        fin_cases i
        · simp [h01Impl.1]
        · simp [h01Impl.2]
        · simp [h21]
      rw [h21, pow_one, pow_one]
      rw [hm]
      exact mul_le_mul' honeImpl le_rfl
    · calc w (algebraMap _ F (Φ.coeff m)) * w (e ^ m 2 - e' ^ m 2) ≤ 1 * (μ * w (e - e')) :=
            mul_le_mul' (hint m) (powLeMul_44 w hμ he heImpl le_rfl _ (by omega))
        _ = μ * w (e - e') := one_mul _
  · have hA : w (a0 ^ m 0 * a1 ^ m 1) ≤ μ := by
      rw [map_mul]
      by_cases hm0 : m 0 = 0
      · have hm1 : m 1 ≠ 0 := fun h => h01Impl ⟨hm0, h⟩
        calc w (a0 ^ m 0) * w (a1 ^ m 1) ≤ 1 * μ :=
              mul_le_mul' (hRangeEqOneLePow a0 _ h0) (hpowImpl a1 _ h1 hm1)
          _ = μ := one_mul _
      · calc w (a0 ^ m 0) * w (a1 ^ m 1) ≤ μ * 1 :=
              mul_le_mul' (hpowImpl a0 _ h0 hm0) (hRangeEqOneLePow a1 _ h1)
          _ = μ := mul_one _
    calc w (algebraMap _ F (Φ.coeff m)) * w (a0 ^ m 0 * a1 ^ m 1) * w (e ^ m 2 - e' ^ m 2) ≤
          1 * μ * w (e - e') := mul_le_mul' (mul_le_mul' (hint m) hA) hd
      _ = μ * w (e - e') := by rw [one_mul]

theorem mvPolynomialLtOne_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c b t : PadicAlgCl p} {u : Valuation F Γ} (hu : PlacePadicAlgClCondition z η b u) (hb : subalgebraInProof c b)
    (hbt : u (η - algebraMap _ F t) < 1) (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    u (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P -
      algebraMap _ F (MvPolynomial.eval ![b, c / b, t] P)) < 1 := by
  obtain ⟨⟨hlg, subgroupZMod_3⟩, hzb, -⟩ := hu
  have hc1 : ∀ a : PadicAlgCl p, a ≠ 0 → u (algebraMap _ F a) = 1 := fun a ha =>
    oneIdentity_341 ((Valuation.ne_zero_iff u).mpr ((_root_.map_ne_zero _).mpr ha)) (hlg _)
      (subgroupZMod_3 a)
  have hcle : ∀ a : PadicAlgCl p, u (algebraMap _ F a) ≤ 1 := fun a => by
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
      exact zero_le
    · exact (hc1 a ha).le
  have hLtOfLtOfLeIdentity_27 : u (z - algebraMap _ F b) ≠ 0 := by
    intro h
    rw [h] at hzb
    simp [primrecSucc] at hzb
  have hAbvEqMemUniv : u (z - algebraMap _ F b) < 1 :=
    oneStrictBound_94 hLtOfLtOfLeIdentity_27 (hlg _) (by rw [hzb]; norm_num)
  have hz : u z ≤ 1 := by
    have e : z = (z - algebraMap _ F b) + algebraMap _ F b := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le hAbvEqMemUniv.le (hcle b))
  have hη : u η ≤ 1 := by
    have e : η = (η - algebraMap _ F t) + algebraMap _ F t := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le hbt.le (hcle t))
  have hcz : u (algebraMap _ F c / z) ≤ 1 ∧
      u (algebraMap _ F c / z - algebraMap _ F (c / b)) < 1 := by
    by_cases hc0 : c = 0
    · simp [hc0]
    have hb0Impl : b ≠ 0 := by
      rintro rfl
      rcases hb.2 with h | h
      · exact hc0 h
      · rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
    have hzvImpl : u z = 1 := by
      have e : z = algebraMap _ F b + (z - algebraMap _ F b) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hc1 b hb0Impl]; exact hAbvEqMemUniv), hc1 b hb0Impl]
    have hz0Impl : z ≠ 0 := fun h => by rw [h, map_zero] at hzvImpl; exact zero_ne_one hzvImpl
    have hAlgebraMapNeMapNeZero : algebraMap (PadicAlgCl p) F b ≠ 0 := (_root_.map_ne_zero _).mpr hb0Impl
    refine ⟨by rw [map_div₀, hzvImpl, div_one]; exact hcle c, ?_⟩
    have e : algebraMap _ F c / z - algebraMap _ F (c / b) =
        algebraMap _ F c * (algebraMap _ F b - z) / (z * algebraMap _ F b) := by
      rw [map_div₀]
      field_simp
    rw [e, map_div₀, map_mul, map_mul, hzvImpl, hc1 b hb0Impl, hc1 c hc0, Valuation.map_sub_swap]
    simpa using hAbvEqMemUniv
  have hx : ∀ i, u (![z, algebraMap _ F c / z, η] i) ≤ 1 := by
    intro i
    fin_cases i
    exacts [hz, hcz.1, hη]
  have hy : ∀ i, u (![algebraMap _ F b, algebraMap _ F (c / b), algebraMap _ F t] i) ≤ 1 := by
    intro i
    fin_cases i
    exacts [hcle _, hcle _, hcle _]
  have hxy : ∀ i, u (![z, algebraMap _ F c / z, η] i -
      ![algebraMap _ F b, algebraMap _ F (c / b), algebraMap _ F t] i) ≤
      max (u (z - algebraMap _ F b)) (max (u (algebraMap _ F c / z - algebraMap _ F (c / b)))
        (u (η - algebraMap _ F t))) := by
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  rw [← mvPolynomialEqAlgebraMap_28]
  refine lt_of_le_of_lt (mvPolynomialLeMul_6 u hx hy hxy P (B := 1) fun m => hcle _) ?_
  rw [one_mul]
  exact max_lt hAbvEqMemUniv (max_lt hcz.2 hbt)

theorem mvPolynomialEqT_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {b t : PadicAlgCl p} {u : Valuation F Γ} (hu : PlacePadicAlgClCondition z η b u)
    (hb : subalgebraInProof c b) (hbt : u (η - algebraMap _ F t) < 1) :
    MvPolynomial.eval ![b, c / b, t] Φ = t := by
  have h1 := mvPolynomialLtOne_4 hu hb hbt Φ
  rw [← hE.root] at h1
  by_contra hNeInProof
  have hne' : MvPolynomial.eval ![b, c / b, t] Φ - t ≠ 0 := sub_ne_zero.mpr hNeInProof
  have hvImpl : u (algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ - t)) = 1 :=
    oneIdentity_341 ((Valuation.ne_zero_iff u).mpr ((_root_.map_ne_zero _).mpr hne'))
      (hu.1.1 _) (hu.1.2 _)
  have e : algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ - t) =
      (η - algebraMap _ F t) - (η - algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ)) := by
    rw [map_sub]
    ring
  have h2 := Valuation.map_sub u (η - algebraMap _ F t)
    (η - algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ))
  rw [← e, hvImpl] at h2
  exact absurd h2 (not_le.mpr (max_lt hbt h1))

theorem normLtMvPolynomial {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a))
    {b t : PadicAlgCl p} (hb : subalgebraInProof c b) (ht : ‖t‖ < 1) (hbt : u b (η - algebraMap _ F t) < 1)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    u b (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P - algebraMap _ F (MvPolynomial.eval ![b, c / b, t] P)) < 1 ∧
      ∀ ε : PadicAlgCl p, ε ≠ 0 → ∃ r : ℝ, 0 < r ∧ ∀ s, IntegralIdentityLogCondition c b s → ‖s‖ < r →
        v b s (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P - algebraMap _ F (MvPolynomial.eval ![b, c / b, t] P)) < v b s (algebraMap _ F ε) := by
  refine ⟨mvPolynomialLtOne_4 (hu b hb) hb hbt P, ?_⟩
  intro ε hε
  have hInjectiveIdentity_17 := mvPolynomialEqT_4 hE (hu b hb) hb hbt
  obtain ⟨M, hM0Impl, hM⟩ := mNeCoeff P
  obtain ⟨C1, frInProof_4, hPadicAlgCl_36⟩ : ∃ C1 : PadicAlgCl p, 1 ≤ ‖C1‖ ∧ ‖c / b ^ 2‖ ≤ ‖C1‖ := by
    by_cases h : ‖c / b ^ 2‖ ≤ 1
    · exact ⟨1, by simp, by simpa using h⟩
    · exact ⟨c / b ^ 2, (not_le.mp h).le, le_rfl⟩
  have hMPos : 0 < ‖M‖ := norm_pos_iff.mpr hM0Impl
  have hNormEqLtOfLtOfLe : 0 < ‖C1‖ := lt_of_lt_of_le one_pos frInProof_4
  have hDivPosIdentity_2 : 0 < ‖ε‖ := norm_pos_iff.mpr hε
  have hcb : ‖c / b‖ < 1 := by
    by_cases hc0 : c = 0
    · simp [hc0]
    have hb0Impl : b ≠ 0 := by
      rintro rfl
      rcases hb.2 with h | h
      · exact hc0 h
      · rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hb0Impl)).mpr (hb.2.resolve_left hc0)
  refine ⟨min (‖ε‖ / (‖M‖ * ‖C1‖)) (if b = 0 then 1 else ‖b‖), ?_, ?_⟩
  · apply lt_min (by positivity)
    split_ifs with hb0Impl
    · exact one_pos
    · exact norm_pos_iff.mpr hb0Impl
  intro s hs hsr
  obtain ⟨subgroupZMod_3, hlg, mvPolynomialInProof_1021, hAckMembershipIdentity⟩ := hvImpl b s hs
  have hs0 : s ≠ 0 := hs.2.1
  have hs1 : ‖s‖ < 1 := hs.2.2.1
  have hPolynomialIdentity_3 : ‖s‖ < ‖ε‖ / (‖M‖ * ‖C1‖) := lt_of_lt_of_le hsr (min_le_left _ _)
  have finsuppSingle_53 : ∀ a : PadicAlgCl p, ‖a‖ < 1 → v b s (algebraMap _ F a) < 1 := fun a ha => by
    have h := algebraMapStrictBound_21 subgroupZMod_3 hlg (a := a) (a' := 1) (by rwa [norm_one])
    rwa [map_one, map_one] at h
  have hAlgebraMapIdentity_190 : ∀ a : PadicAlgCl p, ‖a‖ ≤ 1 → v b s (algebraMap _ F a) ≤ 1 := fun a ha => by
    have h := algebraMapBound_26 subgroupZMod_3 hlg (a := a) (a' := 1) (by rwa [norm_one])
    rwa [map_one, map_one] at h
  have hzb : v b s (z - algebraMap _ F b) = v b s (algebraMap _ F s) := by
    have hg := mvPolynomialInProof_1021 X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_one] at hg
    have hs' : algebraMap (PadicAlgCl p) F s ≠ 0 := (_root_.map_ne_zero _).mpr hs0
    have e : z - algebraMap _ F b =
        (z - algebraMap _ F b) / algebraMap _ F s * algebraMap _ F s := by
      field_simp
    rw [e, map_mul, hg, one_mul]
  have hsC : ‖s‖ ≤ ‖s * C1‖ := by
    rw [norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) frInProof_4
  have hd0Impl : v b s (z - algebraMap _ F b) ≤ v b s (algebraMap _ F (s * C1)) := by
    rw [hzb]
    exact algebraMapBound_26 subgroupZMod_3 hlg hsC
  have hz : v b s z < 1 := by
    have e : z = (z - algebraMap _ F b) + algebraMap _ F b := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt (by rw [hzb]; exact finsuppSingle_53 s hs1) (finsuppSingle_53 b hb.1))
  have hc : v b s (algebraMap _ F c / z) < 1 ∧ v b s (algebraMap _ F c / z -
      algebraMap _ F (c / b)) ≤ v b s (algebraMap _ F (s * C1)) := by
    by_cases hc0 : c = 0
    · simp [hc0]
    have hb0Impl : b ≠ 0 := by
      rintro rfl
      rcases hb.2 with h | h
      · exact hc0 h
      · rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
    have hsbImpl : ‖s‖ < ‖b‖ := by
      have h : min (‖ε‖ / (‖M‖ * ‖C1‖)) (if b = 0 then 1 else ‖b‖) ≤ ‖b‖ := by
        simp only [hb0Impl, ↓reduceIte]
        exact min_le_right _ _
      exact lt_of_lt_of_le hsr h
    have hzvImpl : v b s z = v b s (algebraMap _ F b) := by
      have e : z = algebraMap _ F b + (z - algebraMap _ F b) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _
        (by rw [hzb]; exact algebraMapStrictBound_21 subgroupZMod_3 hlg hsbImpl)]
    have hValuationDistinct_7 : v b s (algebraMap _ F b) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hb0Impl)
    have hz0Impl : z ≠ 0 := by
      intro h
      rw [h, map_zero] at hzvImpl
      exact hValuationDistinct_7 hzvImpl.symm
    have hAlgebraMapNeMapNeZero : algebraMap (PadicAlgCl p) F b ≠ 0 := (_root_.map_ne_zero _).mpr hb0Impl
    constructor
    · rw [map_div₀, hzvImpl, ← map_div₀, ← map_div₀]
      exact finsuppSingle_53 _ hcb
    · have e : algebraMap _ F c / z - algebraMap _ F (c / b) =
          algebraMap _ F (c / b ^ 2) * (algebraMap _ F b - z) * (algebraMap _ F b / z) := by
        rw [map_div₀, map_div₀, map_pow]
        field_simp
      rw [e, map_mul, map_mul, Valuation.map_sub_swap, hzb, map_div₀ (v b s), hzvImpl,
        div_self hValuationDistinct_7, mul_one, ← map_mul (v b s), ← map_mul (algebraMap (PadicAlgCl p) F)]
      apply algebraMapBound_26 subgroupZMod_3 hlg
      rw [norm_mul, norm_mul, mul_comm ‖c / b ^ 2‖]
      exact mul_le_mul_of_nonneg_left hPadicAlgCl_36 (norm_nonneg _)
  have castAddCard : ∀ m, v b s (algebraMap _ F (Φ.coeff m)) ≤ 1 := fun m => hAlgebraMapIdentity_190 _ (hE.int m)
  have hy : ∀ i, v b s (![algebraMap _ F b, algebraMap _ F (c / b), algebraMap _ F t] i) ≤ 1 := by
    intro i
    fin_cases i
    exacts [(finsuppSingle_53 b hb.1).le, (finsuppSingle_53 _ hcb).le, (finsuppSingle_53 t ht).le]
  have algebraMapInProof_172 : v b s (η - algebraMap _ F t) ≤ v b s (algebraMap _ F (s * C1)) := by
    obtain ⟨μ, hμ, h0, h1, he, heImpl, honeImpl⟩ : ∃ μ : Γ, μ < 1 ∧ v b s z ≤ μ ∧
        v b s (algebraMap _ F c / z) ≤ μ ∧ v b s η ≤ μ ∧ v b s (algebraMap _ F t) ≤ μ ∧
        v b s (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ μ :=
      ⟨max (max (v b s z) (v b s (algebraMap _ F c / z))) (max (v b s η)
        (max (v b s (algebraMap _ F t)) (v b s (algebraMap _ F (Φ.coeff (Finsupp.single 2 1)))))),
        max_lt (max_lt hz hc.1) (max_lt hAckMembershipIdentity (max_lt (finsuppSingle_53 t ht) (finsuppSingle_53 _ hE.one))),
        (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
        (le_max_left _ _).trans (le_max_right _ _),
        ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
        ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)⟩
    have hD1 := mvPolynomialLeMul_8 (v b s) hμ.le h0 h1 he heImpl Φ castAddCard honeImpl
    have hx' : ∀ i, v b s (![z, algebraMap _ F c / z, algebraMap _ F t] i) ≤ 1 := by
      intro i
      fin_cases i
      exacts [hz.le, hc.1.le, (finsuppSingle_53 t ht).le]
    have hxy' : ∀ i, v b s (![z, algebraMap _ F c / z, algebraMap _ F t] i -
        ![algebraMap _ F b, algebraMap _ F (c / b), algebraMap _ F t] i) ≤
        v b s (algebraMap _ F (s * C1)) := by
      intro i
      fin_cases i
      · exact hd0Impl
      · exact hc.2
      · show v b s (algebraMap _ F t - algebraMap _ F t) ≤ _
        rw [sub_self, map_zero]
        exact zero_le
    have hD2Impl := mvPolynomialLeMul_6 (v b s) hx' hy hxy' Φ (B := 1) castAddCard
    rw [mvPolynomialEqAlgebraMap_28, hInjectiveIdentity_17, one_mul] at hD2Impl
    apply notLeLeTotalLe hμ
    have e : η - algebraMap _ F t = (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] Φ -
        MvPolynomial.aeval ![z, algebraMap _ F c / z, algebraMap _ F t] Φ) +
        (MvPolynomial.aeval ![z, algebraMap _ F c / z, algebraMap _ F t] Φ -
          algebraMap _ F t) := by
      rw [← hE.root]
      ring
    exact le_trans (le_of_eq (congrArg (v b s) e))
      (le_trans (Valuation.map_add _ _ _) (max_le_max hD1 hD2Impl))
  have hx : ∀ i, v b s (![z, algebraMap _ F c / z, η] i) ≤ 1 := by
    intro i
    fin_cases i
    exacts [hz.le, hc.1.le, hAckMembershipIdentity.le]
  have hxy : ∀ i, v b s (![z, algebraMap _ F c / z, η] i -
      ![algebraMap _ F b, algebraMap _ F (c / b), algebraMap _ F t] i) ≤
      v b s (algebraMap _ F (s * C1)) := by
    intro i
    fin_cases i
    exacts [hd0Impl, hc.2, algebraMapInProof_172]
  have hB : ∀ m, v b s (algebraMap _ F (P.coeff m)) ≤ v b s (algebraMap _ F M) := fun m =>
    algebraMapBound_26 subgroupZMod_3 hlg (hM m)
  rw [← mvPolynomialEqAlgebraMap_28]
  refine lt_of_le_of_lt (mvPolynomialLeMul_6 (v b s) hx hy hxy P hB) ?_
  rw [← map_mul (v b s), ← map_mul (algebraMap (PadicAlgCl p) F)]
  apply algebraMapStrictBound_21 subgroupZMod_3 hlg
  rw [norm_mul, norm_mul]
  have h := (lt_div_iff₀ (by positivity)).mp hPolynomialIdentity_3
  calc ‖M‖ * (‖s‖ * ‖C1‖) = ‖s‖ * (‖M‖ * ‖C1‖) := by ring
    _ < ‖ε‖ := h


theorem primrecSuccIdentity_157 {γ : Γ} (h0 : γ ≠ 0) (n : ℤ) : primrecSucc (γ ^ n) = n * primrecSucc γ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  rw [← WithZero.coe_zpow]
  have h1 : primrecSucc ((x ^ n : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      -(ofLex (Multiplicative.toAdd (x ^ n))).2 := by
    unfold primrecSucc
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  have h2 : primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    unfold primrecSucc
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rw [h1, h2, toAdd_zpow]
  change -(n • ofLex (Multiplicative.toAdd x)).2 = n * -(ofLex (Multiplicative.toAdd x)).2
  rw [Prod.smul_snd, smul_eq_mul]
  ring

theorem algebraMapEqOne_19 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u)
    {k : PadicAlgCl p} (hk : k ≠ 0) : u (algebraMap _ F k) = 1 := by
  have h0 : u (algebraMap _ F k) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hk
  exact oneIdentity_341 h0 (hu.1 _) (hu.2 k)

theorem oneStrictBound_76 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w x < w y) : w (x / y) < 1 := by
  have hy : w y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rw [map_div₀]
  exact (div_lt_one₀ (zero_lt_iff.mpr hy)).mpr h

theorem mulEqAdd_105 {F : Type} [Field F] (Y P S p s : F) (hY : Y ≠ 0) (hS : S ≠ 0)
    (hp : p ≠ 0) (hs : s ≠ 0) :
    Y * P / S / (p / s * Y) - 1 = (1 + (P - p) / p) / (1 + (S - s) / s) - 1 := by
  congr 1
  rw [sub_div, sub_div, div_self hp, div_self hs, add_sub_cancel, add_sub_cancel]
  field_simp

theorem addLtOne_7 {F : Type} [Field F] (w : Valuation F Γ) {X Y : F}
    (hX : w X < 1) (hY : w Y < 1) : w ((1 + X) / (1 + Y) - 1) < 1 := by
  have h1 : w (1 + Y) = 1 := Valuation.map_one_add_of_lt w hY
  have h0 : 1 + Y ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have he : (1 + X) / (1 + Y) - 1 = (X - Y) / (1 + Y) := by
    rw [div_sub_one h0]
    ring
  rw [he, map_div₀, h1, div_one]
  exact Valuation.map_sub_lt w hX hY

theorem normLtAlgebraMap_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a)) {a : PadicAlgCl p} (ha : subalgebraInProof c a)
    (g : F) (hg : g ≠ 0) : ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧
      (∀ ρ, IntegralIdentityLogCondition c a ρ → ‖ρ‖ < r →
        v a ρ (g / (algebraMap _ F κ * (z - algebraMap _ F a) ^ primrecSucc (u a g)) - 1) < 1) ∧
      u a (g / (algebraMap _ F κ * (z - algebraMap _ F a) ^ primrecSucc (u a g)) - 1) < 1 := by
  obtain ⟨hplImpl, hPrimrecSuccIdentity_4, t, ht, hat⟩ := hu a ha
  obtain ⟨n, P, S, hP, hS, hgeqImpl⟩ := mvPolynomialDistinct_28 hE hu ha ht hat g hg
  obtain ⟨hAsIdealIff, hPv⟩ := normLtMvPolynomial hE hvImpl hu ha ht hat P
  obtain ⟨factInProof_2, hCNeAdd⟩ := normLtMvPolynomial hE hvImpl hu ha ht hat S
  set p0 := MvPolynomial.eval ![a, c / a, t] P with hp0
  set s0 := MvPolynomial.eval ![a, c / a, t] S with hs0
  set P' := MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P with hP'
  set S' := MvPolynomial.aeval ![z, algebraMap _ F c / z, η] S with hS'
  set y := z - algebraMap _ F a with hy
  have hp1 : u a (algebraMap _ F p0) = 1 := algebraMapEqOne_19 hplImpl hP
  have hs1 : u a (algebraMap _ F s0) = 1 := algebraMapEqOne_19 hplImpl hS
  have hPa : u a P' = 1 := by
    have h := Valuation.map_eq_of_sub_lt (u a) (x := algebraMap _ F p0) (y := P')
      (by rw [hp1]; exact hAsIdealIff)
    rw [h, hp1]
  have hIsRatBound : u a S' = 1 := by
    have h := Valuation.map_eq_of_sub_lt (u a) (x := algebraMap _ F s0) (y := S')
      (by rw [hs1]; exact factInProof_2)
    rw [h, hs1]
  have hyuImpl : u a y ≠ 0 := by
    intro h
    rw [h] at hPrimrecSuccIdentity_4
    simp [primrecSucc] at hPrimrecSuccIdentity_4
  have hy0 : y ≠ 0 := fun h => hyuImpl (by rw [h, map_zero])
  have hS0 : S' ≠ 0 := fun h => by rw [h, map_zero] at hIsRatBound; exact zero_ne_one hIsRatBound
  have hpF : algebraMap _ F p0 ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hP
  have hsF : algebraMap _ F s0 ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hS
  have hn : primrecSucc (u a g) = n := by
    rw [hgeqImpl, map_div₀, map_mul, map_zpow₀, hPa, hIsRatBound, mul_one, div_one,
      primrecSuccIdentity_157 hyuImpl, hPrimrecSuccIdentity_4, mul_one]
  rw [hn]
  have key : g / (algebraMap _ F (p0 / s0) * y ^ n) - 1 =
      (1 + (P' - algebraMap _ F p0) / algebraMap _ F p0) /
        (1 + (S' - algebraMap _ F s0) / algebraMap _ F s0) - 1 := by
    rw [hgeqImpl, map_div₀]
    exact mulEqAdd_105 _ _ _ _ _ (zpow_ne_zero n hy0) hS0 hpF hsF
  obtain ⟨toLocInProof_2, asIdealInProof_4, hP2⟩ := hPv p0 hP
  obtain ⟨dualInProof_5, hrS, hS2⟩ := hCNeAdd s0 hS
  refine ⟨p0 / s0, div_ne_zero hP hS, min toLocInProof_2 dualInProof_5, lt_min asIdealInProof_4 hrS, ?_, ?_⟩
  · intro ρ hρ hρr
    rw [key]
    exact addLtOne_7 _
      (oneStrictBound_76 _ (hP2 ρ hρ (lt_of_lt_of_le hρr (min_le_left _ _))))
      (oneStrictBound_76 _ (hS2 ρ hρ (lt_of_lt_of_le hρr (min_le_right _ _))))
  · rw [key]
    exact addLtOne_7 _ (oneStrictBound_76 _ (by rw [hp1]; exact hAsIdealIff))
      (oneStrictBound_76 _ (by rw [hs1]; exact factInProof_2))

theorem mvPolynomialEqSupport_41 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z w : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (MvPolynomial.aeval ![C z, C w, (X : F[X])] Φ).coeff 1 =
      ∑ d ∈ Φ.support, if d 2 = 1 then
        algebraMap _ F (Φ.coeff d) * z ^ d 0 * w ^ d 1 else 0 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [Polynomial.algebraMap_apply, ← C_pow, ← C_pow, ← C_mul, ← mul_assoc, ← C_mul,
    coeff_C_mul_X_pow]
  by_cases h : d 2 = 1
  · simp [h, mul_assoc]
  · simp [h, Ne.symm h]

theorem mvPolynomialEqAeval_34 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z w η : F) (Q : (PadicAlgCl p)[X]) :
    MvPolynomial.aeval ![z, w, η]
      (aeval (MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)) Q) = aeval z Q := by
  rw [← Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![z, w, η]) (MvPolynomial.X 0) Q,
    MvPolynomial.aeval_X]
  rfl

theorem supportNeOne {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) :
    (∑ d ∈ Φ.support, if d 2 = 1 then
        algebraMap _ F (Φ.coeff d) * z ^ d 0 * (algebraMap _ F c / z) ^ d 1 else 0) ≠ 1 := by
  intro h
  have hz : z ≠ 0 := hE.free.ne_zero
  set N := ∑ d ∈ Φ.support, d 1 with hN
  have hle : ∀ d ∈ Φ.support, d 1 ≤ N := fun d hd =>
    Finset.single_le_sum (f := fun d : Fin 3 →₀ ℕ => d 1) (fun _ _ => Nat.zero_le _) hd
  set R : (PadicAlgCl p)[X] := ∑ d ∈ Φ.support, if d 2 = 1 then
    C (Φ.coeff d * c ^ d 1) * X ^ (d 0 + N - d 1) else 0 with hR
  have toExtInProof_20 : aeval z R = z ^ N := by
    rw [← mul_one (z ^ N), ← h, Finset.mul_sum, hR, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hle d hd)
    by_cases h2 : d 2 = 1
    · rw [if_pos h2, if_pos h2, hk, show d 0 + (d 1 + k) - d 1 = d 0 + k by omega]
      simp only [map_mul, aeval_C, map_pow, aeval_X, div_eq_mul_inv, pow_add]
      have hz1Impl : z ^ d 1 * (z ^ d 1)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hz)
      linear_combination (-algebraMap _ F (Φ.coeff d) * algebraMap _ F c ^ d 1 * z ^ d 0 *
        z ^ k) * hz1Impl
    · rw [if_neg h2, if_neg h2, map_zero, mul_zero]
  have commuteInProof_56 : R = X ^ N := by
    have := (transcendental_iff.mp hE.free) (R - X ^ N) (by simp [toExtInProof_20])
    exact sub_eq_zero.mp this
  have hc : R.coeff N = (X ^ N : (PadicAlgCl p)[X]).coeff N := by rw [commuteInProof_56]
  rw [hR, Polynomial.finsetSum_coeff, coeff_X_pow_self] at hc
  have hlt : ∀ d : Fin 3 →₀ ℕ, ‖(if d 2 = 1 then
      C (Φ.coeff d * c ^ d 1) * X ^ (d 0 + N - d 1) else 0).coeff N‖ < 1 := by
    intro d
    by_cases h2 : d 2 = 1
    · rw [if_pos h2, coeff_C_mul_X_pow]
      by_cases hN' : N = d 0 + N - d 1
      · rw [if_pos hN']
        by_cases hd : d ∈ Φ.support
        · have h01Impl : d 0 = d 1 := by have := hle d hd; omega
          rw [norm_mul, norm_pow]
          rcases Nat.eq_zero_or_pos (d    1) with h1 | h1
          · have hds : d = Finsupp.single 2 1 := by
              ext i
              fin_cases i <;> simp [h2,   h1, h01Impl.trans h1]
            rw [h1, pow_zero, mul_one,    hds]
            exact hE.one
          · calc ‖Φ.coeff d‖ * ‖c‖ ^ d    1 ≤ 1 * ‖c‖ ^ d 1 := by
                  gcongr; exact hE.int    d
              _ < 1 := by
                  rw [one_mul]
                  exact pow_lt_one₀ (norm_nonneg _) hE.thin h1.ne'
        · rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul, norm_zero]
          exact one_pos
      · rw [if_neg hN', norm_zero]; exact one_pos
    · rw [if_neg h2, coeff_zero, norm_zero]; exact one_pos
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finset_sum_le Φ.support
    (fun d : Fin 3 →₀ ℕ => (if d 2 = 1 then
      C (Φ.coeff d * c ^ d 1) * X ^ (d 0 + N - d 1) else 0).coeff N)
  have := lt_of_le_of_lt hi (hlt i)
  rw [hc, norm_one] at this
  exact lt_irrefl _ this

theorem mvPolynomialDistinct_23 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (x y : F)
    (hx : ∃ A : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ Q : (PadicAlgCl p)[X], Q ≠ 0 ∧
      x = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A / aeval z Q)
    (hy : ∃ A : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ Q : (PadicAlgCl p)[X], Q ≠ 0 ∧
      y = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A / aeval z Q) :
    (∃ A : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ Q : (PadicAlgCl p)[X], Q ≠ 0 ∧
      x + y = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A / aeval z Q) ∧
    (∃ A : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ Q : (PadicAlgCl p)[X], Q ≠ 0 ∧
      x * y = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A / aeval z Q) := by
  obtain ⟨A1, IsNoetherianRingIsAlgebraicCondition, hQ1Impl, rfl⟩ := hx
  obtain ⟨A2, valuationSubringInProof_4, hQ2Impl, rfl⟩ := hy
  have h1 : aeval z IsNoetherianRingIsAlgebraicCondition ≠ 0 := fun h0 => hQ1Impl ((transcendental_iff.mp hE.free) IsNoetherianRingIsAlgebraicCondition h0)
  have h2 : aeval z valuationSubringInProof_4 ≠ 0 := fun h0 => hQ2Impl ((transcendental_iff.mp hE.free) valuationSubringInProof_4 h0)
  set xNeZeroIsHomogeneousXNotMem : MvPolynomial (Fin 3) (PadicAlgCl p) := MvPolynomial.X 0
  refine ⟨⟨A1 * aeval xNeZeroIsHomogeneousXNotMem valuationSubringInProof_4 + aeval xNeZeroIsHomogeneousXNotMem IsNoetherianRingIsAlgebraicCondition * A2, IsNoetherianRingIsAlgebraicCondition * valuationSubringInProof_4,
    mul_ne_zero hQ1Impl hQ2Impl, ?_⟩, ⟨A1 * A2, IsNoetherianRingIsAlgebraicCondition * valuationSubringInProof_4, mul_ne_zero hQ1Impl hQ2Impl, ?_⟩⟩
  · rw [map_add, map_mul, map_mul, mvPolynomialEqAeval_34, mvPolynomialEqAeval_34, map_mul,
      div_add_div _ _ h1 h2]
  · rw [map_mul, map_mul, div_mul_div_comm]

theorem gMemAdjoin_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (g : F) :
    g ∈ Algebra.adjoin (PadicAlgCl p)⟮z⟯ {η} := by
  have hq : (X - MvPolynomial.aeval ![C z, C (algebraMap _ F c / z), X] Φ : F[X]).coeff 1 ≠ 0 := by
    rw [coeff_sub, coeff_X_one, mvPolynomialEqSupport_41]
    exact sub_ne_zero.mpr (Ne.symm (supportNeOne hE))
  have hdegImpl := Polynomial.le_natDegree_of_ne_zero hq
  rw [hE.least] at hdegImpl
  have : Module.Finite (PadicAlgCl p)⟮z⟯ F := Module.finite_of_finrank_pos hdegImpl
  have halg : IsAlgebraic (PadicAlgCl p)⟮z⟯ η := IsAlgebraic.of_finite _ η
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg]
  have hg : g ∈ (IntermediateField.adjoin (PadicAlgCl p)⟮z⟯ {η}).restrictScalars
      (PadicAlgCl p) := by
    rw [IntermediateField.adjoin_adjoin_left, Set.singleton_union, hE.gen]
    exact IntermediateField.mem_top
  exact hg

theorem padicAlgClNeMvPolynomial {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (g : F) :
    ∃ A : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ Q : (PadicAlgCl p)[X], Q ≠ 0 ∧
      g = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A / aeval z Q := by
  have hmem := gMemAdjoin_2 hE g
  induction hmem using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨MvPolynomial.X 2, 1, one_ne_zero, ?_⟩
    simp
  | algebraMap r =>
    obtain ⟨r1, s1, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).mp r.2
    by_cases hs : s1 = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      rw [IntermediateField.algebraMap_apply, hrs, hs]
      simp
    · refine ⟨aeval (MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)) r1, s1, hs, ?_⟩
      rw [mvPolynomialEqAeval_34, IntermediateField.algebraMap_apply, hrs]
  | add x y _ _ hx hy => exact (mvPolynomialDistinct_23 hE x y hx hy).1
  | mul x y _ _ hx hy => exact (mvPolynomialDistinct_23 hE x y hx hy).2

def withZeroMultiplicative_11 (r : ℝ) : Γ :=
  if r = 0 then 0 else
    WithZero.coe (Multiplicative.ofAdd (toLex ((Real.log r, (0 : ℤ)) : ℝ × ℤ)))

theorem mulIdentity_1202 {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    withZeroMultiplicative_11 (r * s) = withZeroMultiplicative_11 r * withZeroMultiplicative_11 s := by
  rcases hr.eq_or_lt with rfl | hr'
  · simp [withZeroMultiplicative_11]
  rcases hs.eq_or_lt with rfl | hs'
  · simp [withZeroMultiplicative_11]
  have h := (mul_pos hr' hs').ne'
  simp only [withZeroMultiplicative_11, if_neg h, if_neg hr'.ne', if_neg hs'.ne', ← WithZero.coe_mul,
    ← ofAdd_add, Real.log_mul hr'.ne' hs'.ne']
  rfl

theorem eqOrLtHrLe {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) :
    withZeroMultiplicative_11 r ≤ withZeroMultiplicative_11 s := by
  rcases hr.eq_or_lt with rfl | hr'
  · simp [withZeroMultiplicative_11]
  have hs : 0 < s := hr'.trans_le h
  simp only [withZeroMultiplicative_11, if_neg hr'.ne', if_neg hs.ne', WithZero.coe_le_coe,
    Multiplicative.ofAdd_le]
  refine Prod.Lex.toLex_le_toLex.mpr ?_
  rcases h.lt_or_eq with h | h
  · exact Or.inl (Real.log_lt_log hr' h)
  · exact Or.inr ⟨by rw [h], le_rfl⟩

theorem oneIdentity_402 : withZeroMultiplicative_11 1 = 1 := by
  simp [withZeroMultiplicative_11]
  rfl

theorem algebraMapEqNorm {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (t : PadicAlgCl p) :
    w (algebraMap _ F t) = withZeroMultiplicative_11 ‖t‖ := by
  by_cases ht : t = 0
  · simp [ht, withZeroMultiplicative_11]
  have hNeInProof : w (algebraMap _ F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff, _root_.map_ne_zero]; exact ht
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hNeInProof
  have h1 := hw.2.1 t
  have h2 := hw.1 (algebraMap _ F t)
  rw [← hm] at h1 h2 ⊢
  simp only [logLeNatAbs, primrecSucc, dif_neg (WithZero.coe_ne_zero), WithZero.unzero_coe] at h1 h2
  simp only [withZeroMultiplicative_11, if_neg (norm_ne_zero_iff.mpr ht), WithZero.coe_inj]
  rw [← h1, ← ofAdd_toAdd m]
  congr 1
  apply (toLex.symm).injective
  ext
  · rfl
  · exact neg_eq_zero.mp h2

theorem powIdentity_1036 {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    withZeroMultiplicative_11 (r ^ n) = withZeroMultiplicative_11 r ^ n := by
  induction n with
  | zero => simpa using oneIdentity_402
  | succ n ih => rw [pow_succ, mulIdentity_1202 (pow_nonneg hr n) hr, ih, pow_succ]

theorem mvPolynomialEqSupport_40 {K F : Type} [Field K] [Field F] [Algebra K F]
    (Q : MvPolynomial (Fin 3) K) (A B Y : F) :
    MvPolynomial.aeval ![A, B, Y] Q = ∑ m ∈ Q.support,
      algebraMap K F (Q.coeff m) * (A ^ m 0 * B ^ m 1 * Y ^ m 2) := by
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_three]
  simp [mul_assoc]

theorem powBoundInProof_1688 {F : Type} [Field F] (w : Valuation F Γ) {A : F} {γ : Γ}
    (hA : w A ≤ γ) (hγ : γ ≤ 1) {n : ℕ} (hn : 1 ≤ n) : w (A ^ n) ≤ γ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_succ, Valuation.map_mul, Valuation.map_pow]
  calc w A ^ k * w A ≤ 1 * γ := mul_le_mul' (pow_le_one' (hA.trans hγ) _) hA
    _ = γ := one_mul γ

theorem powBoundInProof_1578 {F : Type} [Field F] (w : Valuation F Γ) {Y Y' : F} {β : Γ}
    (hY : w Y ≤ β) (hY' : w Y' ≤ β) (k : ℕ) :
    w (Y ^ (k + 1) - Y' ^ (k + 1)) ≤ w (Y - Y') * β ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : Y ^ (k + 1 + 1) - Y' ^ (k + 1 + 1) =
        Y * (Y ^ (k + 1) - Y' ^ (k + 1)) + (Y - Y') * Y' ^ (k + 1) := by ring
    rw [e]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [Valuation.map_mul]
      calc w Y * w (Y ^ (k + 1) - Y' ^ (k + 1)) ≤ β * (w (Y - Y') * β ^ k) :=
            mul_le_mul' hY ih
        _ = w (Y - Y') * β ^ (k + 1) := by rw [pow_succ]; ac_rfl
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact mul_le_mul' le_rfl (pow_le_pow_left' hY' _)

theorem powLeMul_47 {F : Type} [Field F] (w : Valuation F Γ) {Y Y' : F} {γ : Γ}
    (hY : w Y ≤ γ) (hY' : w Y' ≤ γ) (hγ : γ ≤ 1) (k : ℕ) :
    w (Y ^ k - Y' ^ k) ≤ w (Y - Y') ∧ (2 ≤ k → w (Y ^ k - Y' ^ k) ≤ γ * w (Y - Y')) := by
  rcases k with _ | k
  · simp
  have h := powBoundInProof_1578 w hY hY' k
  refine ⟨h.trans ?_, fun hk => h.trans ?_⟩
  · calc w (Y - Y') * γ ^ k ≤ w (Y - Y') * 1 := mul_le_mul' le_rfl (pow_le_one' hγ _)
      _ = _ := mul_one _
  · rw [mul_comm γ]
    have hKBound_4 : γ ^ k ≤ γ := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
      rw [pow_succ]
      calc γ ^ j * γ ≤ 1 * γ := mul_le_mul' (pow_le_one' hγ _) le_rfl
        _ = γ := one_mul γ
    exact mul_le_mul' le_rfl hKBound_4

theorem mEqFinsupp_6 (m : Fin 3 →₀ ℕ) (h0 : m 0 = 0) (h1 : m 1 = 0) (h2 : m 2 = 1) :
    m = Finsupp.single 2 1 := by
  ext i; fin_cases i <;> simp [h0, h1, h2]

theorem mEqZero_4 (m : Fin 3 →₀ ℕ) (h0 : m 0 = 0) (h1 : m 1 = 0) (h2 : m 2 = 0) :
    m = 0 := by
  ext i; fin_cases i <;> simp [h0, h1, h2]

theorem mvPolynomialLeMul_14 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (Q : MvPolynomial (Fin 3) K) {A B Y Y' : F} {β γ : Γ} (hγ : γ ≤ 1) (hA : w A ≤ γ)
    (hB : w B ≤ γ) (hY : w Y ≤ γ) (hY' : w Y' ≤ γ)
    (hQ : ∀ m, w (algebraMap K F (Q.coeff m)) ≤ β) :
    w (MvPolynomial.aeval ![A, B, Y] Q - MvPolynomial.aeval ![A, B, Y'] Q) ≤
      β * w (Y - Y') := by
  rw [mvPolynomialEqSupport_40, mvPolynomialEqSupport_40, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun m _ => ?_
  rw [← mul_sub, ← mul_sub, Valuation.map_mul, Valuation.map_mul]
  refine mul_le_mul' (hQ m) ?_
  have hAB : w (A ^ m 0 * B ^ m 1) ≤ 1 := by
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_one' (pow_le_one' (hA.trans hγ) _) (pow_le_one' (hB.trans hγ) _)
  calc w (A ^ m 0 * B ^ m 1) * w (Y ^ m 2 - Y' ^ m 2) ≤ 1 * w (Y - Y') :=
        mul_le_mul' hAB (powLeMul_47 w hY hY' hγ _).1
    _ = _ := one_mul _

theorem mvPolynomialLeMul_4 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (Q : MvPolynomial (Fin 3) K) {A B Y Y' : F} {γ : Γ} (hγ : γ ≤ 1) (hA : w A ≤ γ)
    (hB : w B ≤ γ) (hY : w Y ≤ γ) (hY' : w Y' ≤ γ)
    (hQ : ∀ m, w (algebraMap K F (Q.coeff m)) ≤ 1)
    (hQ2Impl : w (algebraMap K F (Q.coeff (Finsupp.single 2 1))) ≤ γ) :
    w (MvPolynomial.aeval ![A, B, Y] Q - MvPolynomial.aeval ![A, B, Y'] Q) ≤
      γ * w (Y - Y') := by
  rw [mvPolynomialEqSupport_40, mvPolynomialEqSupport_40, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun m _ => ?_
  rw [← mul_sub, ← mul_sub, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
    Valuation.map_pow, Valuation.map_pow]
  have hs := powLeMul_47 w hY hY' hγ (m 2)
  have hA1 : w A ^ m 0 ≤ 1 := pow_le_one' (hA.trans hγ) _
  have hB1 : w B ^ m 1 ≤ 1 := pow_le_one' (hB.trans hγ) _
  by_cases h0 : m 0 = 0
  · by_cases h1 : m 1 = 0
    · simp only [h0, h1, pow_zero, one_mul]
      rcases Nat.lt_or_ge (m 2) 2 with h2 | h2
      · rcases (by omega : m 2 = 0 ∨ m 2 = 1) with h2 | h2
        · simp [h2]
        · have hm := mEqFinsupp_6 m h0 h1 h2
          rw [h2, pow_one, pow_one, hm]
          exact mul_le_mul' hQ2Impl le_rfl
      · calc w (algebraMap K F (Q.coeff m)) * w (Y ^ m 2 - Y' ^ m 2) ≤ 1 * (γ * w (Y - Y')) :=
            mul_le_mul' (hQ m) (hs.2 h2)
          _ = _ := one_mul _
    · have hB' : w B ^ m 1 ≤ γ := by
        rw [← Valuation.map_pow]; exact powBoundInProof_1688 w hB hγ (by omega)
      calc w (algebraMap K F (Q.coeff m)) * (w A ^ m 0 * w B ^ m 1 * w (Y ^ m 2 - Y' ^ m 2))
          ≤ 1 * (1 * γ * w (Y - Y')) :=
            mul_le_mul' (hQ m) (mul_le_mul' (mul_le_mul' hA1 hB') hs.1)
        _ = _ := by rw [one_mul, one_mul]
  · have hA' : w A ^ m 0 ≤ γ := by
      rw [← Valuation.map_pow]; exact powBoundInProof_1688 w hA hγ (by omega)
    calc w (algebraMap K F (Q.coeff m)) * (w A ^ m 0 * w B ^ m 1 * w (Y ^ m 2 - Y' ^ m 2))
        ≤ 1 * (γ * 1 * w (Y - Y')) :=
          mul_le_mul' (hQ m) (mul_le_mul' (mul_le_mul' hA' hB1) hs.1)
      _ = _ := by rw [one_mul, mul_one]

theorem mvPolynomialLeMax_7 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (Q : MvPolynomial (Fin 3) K) {A B Y : F} {γ : Γ} (hγ : γ ≤ 1) (hA : w A ≤ γ)
    (hB : w B ≤ γ) (hY : w Y ≤ 1)
    (hQ : ∀ m, w (algebraMap K F (Q.coeff m)) ≤ 1) (hAevalGtElim : w (algebraMap K F (Q.coeff 0)) ≤ γ)
    (hQ2Impl : w (algebraMap K F (Q.coeff (Finsupp.single 2 1))) ≤ γ) :
    w (MvPolynomial.aeval ![A, B, Y] Q) ≤ max γ (w Y * w Y) := by
  rw [mvPolynomialEqSupport_40]
  refine Valuation.map_sum_le _ fun m _ => ?_
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
    Valuation.map_pow, Valuation.map_pow]
  have hA1 : w A ^ m 0 ≤ 1 := pow_le_one' (hA.trans hγ) _
  have hB1 : w B ^ m 1 ≤ 1 := pow_le_one' (hB.trans hγ) _
  have hHahnSeriesIdentity : w Y ^ m 2 ≤ 1 := pow_le_one' hY _
  by_cases h0 : m 0 = 0
  · by_cases h1 : m 1 = 0
    · rw [h0, h1, pow_zero, pow_zero, one_mul, one_mul]
      rcases Nat.lt_or_ge (m 2) 2 with h2 | h2
      · rcases (by omega : m 2 = 0 ∨ m 2 = 1) with h2 | h2
        · rw [h2, pow_zero, mul_one, mEqZero_4 m h0 h1 h2]
          exact hAevalGtElim.trans (le_max_left _ _)
        · rw [h2, pow_one, mEqFinsupp_6 m h0 h1 h2]
          calc w (algebraMap K F (Q.coeff (Finsupp.single 2 1))) * w Y ≤ γ * 1 :=
              mul_le_mul' hQ2Impl hY
            _ ≤ _ := (mul_one γ).le.trans (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h2
        rw [hk, pow_succ, pow_succ]
        calc w (algebraMap K F (Q.coeff m)) * (w Y ^ k * w Y * w Y) ≤ 1 * (1 * w Y * w Y) :=
            mul_le_mul' (hQ m) (mul_le_mul' (mul_le_mul' (pow_le_one' hY _) le_rfl) le_rfl)
          _ = _ := by rw [one_mul, one_mul]
    · have hB' : w B ^ m 1 ≤ γ := by
        rw [← Valuation.map_pow]; exact powBoundInProof_1688 w hB hγ (by omega)
      refine le_trans ?_ (le_max_left _ _)
      calc w (algebraMap K F (Q.coeff m)) * (w A ^ m 0 * w B ^ m 1 * w Y ^ m 2)
          ≤ 1 * (1 * γ * 1) := mul_le_mul' (hQ m) (mul_le_mul' (mul_le_mul' hA1 hB') hHahnSeriesIdentity)
        _ = _ := by rw [one_mul, one_mul, mul_one]
  · have hA' : w A ^ m 0 ≤ γ := by
      rw [← Valuation.map_pow]; exact powBoundInProof_1688 w hA hγ (by omega)
    refine le_trans ?_ (le_max_left _ _)
    calc w (algebraMap K F (Q.coeff m)) * (w A ^ m 0 * w B ^ m 1 * w Y ^ m 2)
        ≤ 1 * (γ * 1 * 1) := mul_le_mul' (hQ m) (mul_le_mul' (mul_le_mul' hA' hB1) hHahnSeriesIdentity)
      _ = _ := by rw [one_mul, mul_one, mul_one]

theorem mEqAeval_2 {K F : Type} [Field K] [Field F] [Algebra K F] {z : F}
    (hz : z ≠ 0) (c : K) (y : F)
    (hy : y ∈ Algebra.adjoin K ({z, algebraMap K F c / z} : Set F)) :
    ∃ L : K[X], ∃ m : ℕ, (c = 0 → m = 0) ∧ y = aeval z L / z ^ m := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨X, 0, fun _ => rfl, by simp⟩
    · by_cases hc : c = 0
      · exact ⟨0, 0, fun _ => rfl, by simp [hc]⟩
      · exact ⟨C c, 1, fun h => (hc h).elim, by simp⟩
  | algebraMap t => exact ⟨C t, 0, fun _ => rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨L1, m1, h1, rfl⟩ := hx
    obtain ⟨L2, prodEqMul, h2, rfl⟩ := hy
    refine ⟨L1 * X ^ prodEqMul + L2 * X ^ m1, m1 + prodEqMul, fun h => by rw [h1 h, h2 h], ?_⟩
    simp only [map_add, map_mul, map_pow, aeval_X]
    field_simp
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨L1, m1, h1, rfl⟩ := hx
    obtain ⟨L2, prodEqMul, h2, rfl⟩ := hy
    refine ⟨L1 * L2, m1 + prodEqMul, fun h => by rw [h1 h, h2 h], ?_⟩
    rw [map_mul, pow_add, div_mul_div_comm]

theorem mvPolynomialMemS_2 {K F : Type} [Field K] [Field F] [Algebra K F] (S : Subalgebra K F)
    (Q : MvPolynomial (Fin 3) K) {A B Y : F} (hA : A ∈ S) (hB : B ∈ S) (hY : Y ∈ S) :
    MvPolynomial.aeval ![A, B, Y] Q ∈ S := by
  have h : (MvPolynomial.aeval ![A, B, Y]).range ≤ S := by
    rw [← Algebra.adjoin_range_eq_range_aeval, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simpa
  exact h (AlgHom.mem_range_self _ Q)

def mvPolynomialAeval_69 {K F : Type} [Field K] [Field F] [Algebra K F] (z : F) (c : K)
    (Φ : MvPolynomial (Fin 3) K) : ℕ → F
  | 0 => 0
  | N + 1 => MvPolynomial.aeval ![z, algebraMap K F c / z, mvPolynomialAeval_69 z c Φ N] Φ

theorem adjoinMembership_32 {K F : Type} [Field K] [Field F] [Algebra K F] (z : F) (c : K)
    (Φ : MvPolynomial (Fin 3) K) (N : ℕ) :
    mvPolynomialAeval_69 z c Φ N ∈ Algebra.adjoin K ({z, algebraMap K F c / z} : Set F) := by
  induction N with
  | zero => exact Subalgebra.zero_mem _
  | succ N ih =>
    exact mvPolynomialMemS_2 _ Φ (Algebra.subset_adjoin (by simp))
      (Algebra.subset_adjoin (by simp)) ih

theorem oneLeAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (s : PadicAlgCl p) :
    1 ≤ w ((z - algebraMap _ F a) / algebraMap _ F ρ + algebraMap _ F s) ∧
      withZeroMultiplicative_11 ‖s‖ ≤ w ((z - algebraMap _ F a) / algebraMap _ F ρ + algebraMap _ F s) := by
  have h := hw.2.2.1 (X + C s)
  simp only [map_add, aeval_X, aeval_C] at h
  rw [h]
  constructor
  · have h1 : (X + C s).coeff 1 ≠ 0 := by simp
    calc (1 : Γ) = w (algebraMap _ F ((X + C s).coeff 1)) := by simp
      _ ≤ _ := Finset.le_sup (f := fun n => w (algebraMap _ F ((X + C s).coeff n)))
          (mem_support_iff.mpr h1)
  · by_cases hs : s = 0
    · simp [hs, withZeroMultiplicative_11]
    · have h0 : (X + C s).coeff 0 ≠ 0 := by simp [hs]
      calc withZeroMultiplicative_11 ‖s‖ = w (algebraMap       _ F ((X + C s).coeff 0)) := by
            simp [algebraMapEqNorm hw]
        _ ≤ _ := Finset.le_sup (f := fun n => w (algebraMap _ F ((X + C s).coeff n)))
          (mem_support_iff.mpr h0)

theorem maxBound_129 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (hρ : ρ ≠ 0) :
    w z ≤ withZeroMultiplicative_11 (max ‖a‖ ‖ρ‖) ∧ withZeroMultiplicative_11 (max ‖a‖ ‖ρ‖) ≤ w z := by
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by rw [_root_.map_ne_zero]; exact hρ
  set T := (z - algebraMap _ F a) / algebraMap _ F ρ with hT
  have coefficientNormInProof : w T = 1 := by
    have h := hw.2.2.1 X
    simp only [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one] at h
    exact h
  constructor
  · have e : z = algebraMap _ F a + algebraMap _ F ρ * T := by rw [hT]; field_simp; ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [algebraMapEqNorm hw]
      exact eqOrLtHrLe (norm_nonneg _) (le_max_left _ _)
    · rw [Valuation.map_mul, coefficientNormInProof, mul_one, algebraMapEqNorm hw]
      exact eqOrLtHrLe (norm_nonneg _) (le_max_right _ _)
  · have e : z = algebraMap _ F ρ * (T + algebraMap _ F (a / ρ)) := by
      rw [hT, map_div₀]; field_simp; ring
    have hg := oneLeAlgebraMap hw (a / ρ)
    rw [e, Valuation.map_mul, algebraMapEqNorm hw]
    rcases le_total ‖a‖ ‖ρ‖ with h | h
    · rw [max_eq_right h]
      calc withZeroMultiplicative_11 ‖ρ‖ = withZeroMultiplicative_11 ‖ρ‖ * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul' le_rfl hg.1
    · rw [max_eq_left h]
      have e2 : ‖a‖ = ‖ρ‖ * ‖a / ρ‖ := by
        rw [norm_div]; field_simp [norm_ne_zero_iff.mpr hρ]
      rw [e2, mulIdentity_1202 (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul' le_rfl hg.2

theorem algebraMapBound_29 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {a ρ : PadicAlgCl p}
    {w : Valuation F Γ} (hw : MvPolynomialCardCondition_27 z η a ρ w) (ha : IntegralIdentityLogCondition c a ρ) {r1 r2 μ : ℝ}
    (h1 : 0 ≤ r1) (hc : c = 0 ∨ ‖c‖ < r1) (hR1 : r1 ≤ max ‖a‖ ‖ρ‖) (hR2Impl : max ‖a‖ ‖ρ‖ ≤ r2)
    (hμ1 : μ < 1) (hMulLeD : r2 ≤ μ) (hNormBound_3 : ‖c‖ / r1 ≤ μ) (hμ0 : ‖Φ.coeff 0‖ ≤ μ)
    (coeffFinsupp_4 : ‖Φ.coeff (Finsupp.single 2 1)‖ ≤ μ) :
    w z ≤ withZeroMultiplicative_11 μ ∧ w (algebraMap _ F c / z) ≤ withZeroMultiplicative_11 μ ∧
      w η ≤ withZeroMultiplicative_11 μ ∧ (∀ m, w (algebraMap _ F (Φ.coeff m)) ≤ 1) ∧
      w (algebraMap _ F (Φ.coeff 0)) ≤ withZeroMultiplicative_11 μ ∧
      w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ withZeroMultiplicative_11 μ := by
  have hSubMemIdeal_2 : withZeroMultiplicative_11 μ ≤ 1 := by
    rw [← oneIdentity_402]
    exact eqOrLtHrLe (le_trans (norm_nonneg _) hμ0) hμ1.le
  obtain ⟨hzu, hzlImpl⟩ := maxBound_129 hw ha.2.1
  have hz : w z ≤ withZeroMultiplicative_11 μ :=
    hzu.trans (eqOrLtHrLe (le_max_of_le_left (norm_nonneg _)) (hR2Impl.trans hMulLeD))
  have hcz : w (algebraMap _ F c / z) ≤ withZeroMultiplicative_11 μ := by
    rcases hc with hc | hc
    · simp [hc]
    have hr1 : 0 < r1 := lt_of_le_of_lt (norm_nonneg _) hc
    have hG1Impl : withZeroMultiplicative_11 r1 ≤ w z := (eqOrLtHrLe h1 hR1).trans hzlImpl
    have hByIdentity_326 : 0 < withZeroMultiplicative_11 r1 := by
      simp only [withZeroMultiplicative_11, if_neg hr1.ne']
      exact WithZero.zero_lt_coe _
    rw [Valuation.map_div, div_le_iff₀ (hByIdentity_326.trans_le hG1Impl), algebraMapEqNorm hw]
    have e : ‖c‖ = ‖c‖ / r1 * r1 := by field_simp
    rw [e, mulIdentity_1202 (div_nonneg (norm_nonneg _) h1) h1]
    exact mul_le_mul' (eqOrLtHrLe (div_nonneg (norm_nonneg _) h1) hNormBound_3) hG1Impl
  have castAddCard : ∀ m, w (algebraMap _ F (Φ.coeff m)) ≤ 1 := fun m => by
    rw [algebraMapEqNorm hw, ← oneIdentity_402]
    exact eqOrLtHrLe (norm_nonneg _) (hE.int m)
  have mvPowerSeriesConstantCoeff_4 : w (algebraMap _ F (Φ.coeff 0)) ≤ withZeroMultiplicative_11 μ := by
    rw [algebraMapEqNorm hw]; exact eqOrLtHrLe (norm_nonneg _) hμ0
  have castAddCard_2 : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ withZeroMultiplicative_11 μ := by
    rw [algebraMapEqNorm hw]; exact eqOrLtHrLe (norm_nonneg _) coeffFinsupp_4
  refine ⟨hz, hcz, ?_, castAddCard, mvPowerSeriesConstantCoeff_4, castAddCard_2⟩
  have hOneBound_22 : w η < 1 := hw.2.2.2
  have h := mvPolynomialLeMax_7 w Φ hSubMemIdeal_2 hz hcz hOneBound_22.le castAddCard mvPowerSeriesConstantCoeff_4 castAddCard_2
  rw [← hE.root] at h
  by_contra hlt
  push_neg at hlt
  have hNeInProof : w η ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hlt)
  have h' : w η ≤ w η * w η := by
    rcases le_max_iff.mp h with h | h
    · exact absurd h (not_le.mpr hlt)
    · exact h
  have h'' : w η * w η < w η * 1 := mul_lt_mul_of_pos_left hOneBound_22 (zero_lt_iff.mpr hNeInProof)
  rw [mul_one] at h''
  exact absurd (h'.trans_lt h'') (lt_irrefl _)


theorem mvPolynomialAeval_52 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1) (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    PadicAlgClMaxCondition z c v r1 r2 (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P) := by
  intro ε hε
  have hz0Impl : z ≠ 0 := hE.free.ne_zero
  set μ : ℝ := max (max ‖Φ.coeff 0‖ ‖Φ.coeff (Finsupp.single 2 1)‖) (max r2 (‖c‖ / r1))
    with hμ
  have hμ0 : 0 ≤ μ := le_max_of_le_left (le_max_of_le_left (norm_nonneg _))
  have hμ1 : μ < 1 := by
    refine max_lt (max_lt hE.zero hE.one) (max_lt h2 ?_)
    rcases hc with hc | hc
    · simp [hc]
    · exact (div_lt_one (lt_of_le_of_lt (norm_nonneg _) hc)).mpr hc
  set γ := withZeroMultiplicative_11 μ with hγ
  have hSubMemIdeal_2 : γ ≤ 1 := by
    rw [hγ, ← oneIdentity_402]; exact eqOrLtHrLe hμ0 hμ1.le
  set affineHeightIdeal : ℝ := ∑ m ∈ P.support, ‖P.coeff m‖ with hAddIdentity_11
  have hAddNonnegIdentity_3 : 0 ≤ affineHeightIdeal := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hCm : ∀ m, ‖P.coeff m‖ ≤ affineHeightIdeal := fun m => by
    by_cases hm : m ∈ P.support
    · exact Finset.single_le_sum (f := fun m => ‖P.coeff m‖) (fun _ _ => norm_nonneg _) hm
    · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]; exact hAddNonnegIdentity_3
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (div_pos (norm_pos_iff.mpr hε) (by linarith : (0 : ℝ) < affineHeightIdeal + 1)) hμ1
  have hCNImpl : affineHeightIdeal * μ ^ N ≤ ‖ε‖ := by
    have h3 := (lt_div_iff₀ (by linarith : (0 : ℝ) < affineHeightIdeal + 1)).mp hN
    nlinarith [pow_nonneg hμ0 N]
  set S := Algebra.adjoin (PadicAlgCl p) ({z, algebraMap _ F c / z} : Set F)
  have hmem : MvPolynomial.aeval ![z, algebraMap _ F c / z, mvPolynomialAeval_69 z c Φ N] P ∈ S :=
    mvPolynomialMemS_2 S P (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))
      (adjoinMembership_32 z c Φ N)
  obtain ⟨L, m, hm, hL⟩ := mEqAeval_2 hz0Impl c _ hmem
  refine ⟨L, m, fun h => hm ?_, ?_⟩
  · rcases hc with hc | hc
    · exact hc
    · rw [h] at hc; exact absurd hc (not_lt.mpr (norm_nonneg _))
  intro a ρ ha hR1 hR2Impl
  have hw := hvImpl a ρ ha
  obtain ⟨hz, hcz, hη, castAddCard, mvPowerSeriesConstantCoeff_4, castAddCard_2⟩ := algebraMapBound_29 hE hw ha h1 hc hR1 hR2Impl hμ1
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
    (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
  have hitImpl : ∀ n, v a ρ (mvPolynomialAeval_69 z c Φ n) ≤ γ ∧
      v a ρ (η - mvPolynomialAeval_69 z c Φ n) ≤ γ ^ n := by
    intro n
    induction n with
    | zero => simp only [mvPolynomialAeval_69, Valuation.map_zero, sub_zero, pow_zero]
              exact ⟨zero_le', hw.2.2.2.le⟩
    | succ n ih =>
      constructor
      · refine (mvPolynomialLeMax_7 _ Φ hSubMemIdeal_2 hz hcz (ih.1.trans hSubMemIdeal_2) castAddCard mvPowerSeriesConstantCoeff_4 castAddCard_2).trans
          (max_le le_rfl ?_)
        calc v a ρ (mvPolynomialAeval_69 z c Φ n) * v a ρ (mvPolynomialAeval_69 z c Φ n) ≤ γ * 1 :=
            mul_le_mul' ih.1 (ih.1.trans hSubMemIdeal_2)
          _ = γ := mul_one γ
      · show v a ρ (η - MvPolynomial.aeval ![z, algebraMap _ F c / z,
          mvPolynomialAeval_69 z c Φ n] Φ) ≤ γ ^ (n + 1)
        conv_lhs => rw [hE.root]
        refine (mvPolynomialLeMul_4 _ Φ hSubMemIdeal_2 hz hcz hη ih.1 castAddCard castAddCard_2).trans ?_
        rw [pow_succ, mul_comm (γ ^ n)]
        exact mul_le_mul' le_rfl ih.2
  rw [← hL]
  have hP : ∀ m, v a ρ (algebraMap _ F (P.coeff m)) ≤ withZeroMultiplicative_11 affineHeightIdeal := fun m => by
    rw [algebraMapEqNorm hw]; exact eqOrLtHrLe (norm_nonneg _) (hCm m)
  calc _ ≤ withZeroMultiplicative_11 affineHeightIdeal * v a ρ (η - mvPolynomialAeval_69 z c Φ N) :=
        mvPolynomialLeMul_14 _ P hSubMemIdeal_2 hz hcz hη (hitImpl N).1 hP
    _ ≤ withZeroMultiplicative_11 affineHeightIdeal * γ ^ N := mul_le_mul' le_rfl (hitImpl N).2
    _ = withZeroMultiplicative_11 (affineHeightIdeal * μ ^ N) := by
        rw [mulIdentity_1202 hAddNonnegIdentity_3 (pow_nonneg hμ0 N), powIdentity_1036 hμ0]
    _ ≤ withZeroMultiplicative_11 ‖ε‖ := eqOrLtHrLe (mul_nonneg hAddNonnegIdentity_3 (pow_nonneg hμ0 N)) hCNImpl
    _ = v a ρ (algebraMap _ F ε) := (algebraMapEqNorm hw ε).symm

theorem iffWithZeroNeZeroIffExists_5 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : primrecSucc γ = 0)
    (h2 : primrecSucc δ = 0) : γ ≤ δ ↔ logLeNatAbs γ ≤ logLeNatAbs δ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  have hLogLeLx : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by simp [logLeNatAbs]
  have hLogBound_51 : logLeNatAbs (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by simp [logLeNatAbs]
  have subringIdentity_59 : primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by simp [primrecSucc]
  have hPrimrecSuccEqZero_6 : primrecSucc (y : Γ) = -(ofLex (Multiplicative.toAdd y)).2 := by simp [primrecSucc]
  rw [subringIdentity_59, neg_eq_zero] at h1
  rw [hPrimrecSuccEqZero_6, neg_eq_zero] at h2
  rw [hLogLeLx, hLogBound_51, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [h1, h2]⟩

theorem algebraMapIffNorm_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w : Valuation F Γ} (h0 : ∀ g, primrecSucc (w g) = 0)
    (hl : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖) (s t : PadicAlgCl p) :
    w (algebraMap _ F s) ≤ w (algebraMap _ F t) ↔ ‖s‖ ≤ ‖t‖ := by
  by_cases hs : s = 0
  · simp [hs]
  have hs' : w (algebraMap _ F s) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr hs
  by_cases ht : t = 0
  · subst ht
    simp only [map_zero, norm_zero]
    constructor
    · intro h
      exact absurd (le_antisymm h zero_le) hs'
    · intro h
      exact absurd (norm_le_zero_iff.mp h) hs
  have ht' : w (algebraMap _ F t) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr ht
  rw [iffWithZeroNeZeroIffExists_5 hs' ht' (h0 _) (h0 _), hl, hl,
    Real.log_le_log_iff (norm_pos_iff.mpr hs) (norm_pos_iff.mpr ht)]

theorem normEqMax_7 {p : ℕ} [Fact p.Prime] (s t : PadicAlgCl p) :
    ∃ u : PadicAlgCl p, ‖u‖ = max ‖s‖ ‖t‖ := by
  by_cases h : ‖s‖ ≤ ‖t‖
  · exact ⟨t, (max_eq_right h).symm⟩
  · exact ⟨s, (max_eq_left (le_of_not_ge h)).symm⟩

theorem algebraMapEqMax_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (s t : PadicAlgCl p) :
    w (algebraMap _ F s + algebraMap _ F t * ((z - algebraMap _ F a) / algebraMap _ F ρ)) =
      max (w (algebraMap _ F s)) (w (algebraMap _ F t)) := by
  have h := hw.2.2.1 (C s + C t * X)
  simp only [map_add, map_mul, aeval_C, aeval_X] at h
  rw [h]
  have hc : ∀ n, (C s + C t * X).coeff n = (if n = 0 then s else 0) + if n = 1 then t else 0 := by
    intro n
    rw [coeff_add, coeff_C, coeff_C_mul_X]
  apply le_antisymm
  · apply Finset.sup_le
    intro n hn
    rw [Polynomial.mem_support_iff, hc] at hn
    rw [hc]
    rcases n with _ | _ | n
    · simp
    · simp
    · simp at hn
  · apply max_le
    · by_cases hs : s = 0
      · simp [hs]
      · have h0 : (0 : ℕ) ∈ (C s + C t * X).support := by
          rw [Polynomial.mem_support_iff, hc]
          simpa using hs
        have := Finset.le_sup (f := fun n => w (algebraMap _ F ((C s + C t * X).coeff n))) h0
        simpa [hc] using this
    · by_cases ht : t = 0
      · simp [ht]
      · have h1 : (1 : ℕ) ∈ (C s + C t * X).support := by
          rw [Polynomial.mem_support_iff, hc]
          simpa using ht
        have := Finset.le_sup (f := fun n => w (algebraMap _ F ((C s + C t * X).coeff n))) h1
        simpa [hc] using this

theorem normEqMax_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (hρ : ρ ≠ 0) (γ : PadicAlgCl p) :
    ∃ u : PadicAlgCl p, ‖u‖ = max ‖a - γ‖ ‖ρ‖ ∧
      w (z - algebraMap _ F γ) = w (algebraMap _ F u) := by
  have hLamBound_4 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).mpr hρ
  have he : z - algebraMap _ F γ = algebraMap _ F (a - γ) +
      algebraMap _ F ρ * ((z - algebraMap _ F a) / algebraMap _ F ρ) := by
    rw [map_sub]
    field_simp
    ring
  obtain ⟨u, hu⟩ := normEqMax_7 (a - γ) ρ
  refine ⟨u, hu, ?_⟩
  rw [he, algebraMapEqMax_4 hw]
  have vle := algebraMapIffNorm_5 hw.1 hw.2.1
  apply le_antisymm
  · apply max_le
    · rw [vle, hu]; exact le_max_left _ _
    · rw [vle, hu]; exact le_max_right _ _
  · rcases le_total ‖a - γ‖ ‖ρ‖ with h | h
    · exact le_max_of_le_right (by rw [vle, hu, max_eq_right h])
    · exact le_max_of_le_left (by rw [vle, hu, max_eq_left h])

theorem normEqMax_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (hρ : ρ ≠ 0) :
    ∃ s : PadicAlgCl p, ‖s‖ = max ‖a‖ ‖ρ‖ ∧ w z = w (algebraMap _ F s) := by
  obtain ⟨s, hs, h⟩ := normEqMax_8 hw hρ 0
  exact ⟨s, by simpa using hs, by simpa using h⟩

theorem aevalBound_15 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z : F) (L : (PadicAlgCl p)[X]) :
    ∃ M : PadicAlgCl p, ∀ w : Valuation F Γ, (∀ g, primrecSucc (w g) = 0) →
      (∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖) → w z ≤ 1 →
        w (aeval z L) ≤ w (algebraMap _ F M) := by
  induction L using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨M1Impl, h1⟩ := hP
    obtain ⟨M2, h2⟩ := hQ
    obtain ⟨M, hM⟩ := normEqMax_7 M1Impl M2
    refine ⟨M, fun w h0 hl hz => ?_⟩
    have vle := algebraMapIffNorm_5 h0 hl
    rw [map_add]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · exact (h1 w h0 hl hz).trans ((vle _ _).mpr (by rw [hM]; exact le_max_left _ _))
    · exact (h2 w h0 hl hz).trans ((vle _ _).mpr (by rw [hM]; exact le_max_right _ _))
  | monomial n t =>
    refine ⟨t, fun w h0 hl hz => ?_⟩
    rw [aeval_monomial, map_mul, map_pow]
    exact mul_le_of_le_one_right' (pow_le_one' hz n)

theorem maxLeAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) {r1 r2 : ℝ} (h1 : 0 ≤ r1)
    (h2 : r2 < 1) {x : F} (hx : PadicAlgClMaxCondition z c v r1 r2 x) :
    ∃ C : PadicAlgCl p, 1 ≤ ‖C‖ ∧ ∀ a ρ, IntegralIdentityLogCondition c a ρ → r1 ≤ max ‖a‖ ‖ρ‖ → max ‖a‖ ‖ρ‖ ≤ r2 →
      v a ρ x ≤ v a ρ (algebraMap _ F C) := by
  obtain ⟨L, m, hm, hL⟩ := hx 1 one_ne_zero
  obtain ⟨M, hM⟩ := aevalBound_15 z L
  obtain ⟨s0, hs0, hPadicAlgCl_43⟩ : ∃ s0 : PadicAlgCl p, s0 ≠ 0 ∧ (m ≠ 0 → ‖s0‖ ≤ r1) := by
    by_cases hm0 : m = 0
    · exact ⟨1, one_ne_zero, fun h => absurd hm0 h⟩
    · have hr1 : 0 < r1 := lt_of_le_of_ne h1 (fun h => hm0 (hm h.symm))
      obtain ⟨s0, hs, hs'⟩ := NormedField.exists_norm_lt (PadicAlgCl p) hr1
      exact ⟨s0, norm_pos_iff.mp hs, fun _ => hs'.le⟩
  obtain ⟨C, hC⟩ := normEqMax_7 (M * s0⁻¹ ^ m) 1
  refine ⟨C, by rw [hC, norm_one]; exact le_max_right _ _, fun a ρ ha hr1 hr2Impl => ?_⟩
  have hw := hvImpl a ρ ha
  have vle := algebraMapIffNorm_5 hw.1 hw.2.1
  obtain ⟨s, hs, hz⟩ := normEqMax_4 hw ha.2.1
  have hz1Impl : v a ρ z ≤ 1 := by
    have h1Impl : (1 : Γ) = v a ρ (algebraMap (PadicAlgCl p) F 1) := by simp
    rw [hz, h1Impl, vle, hs, norm_one]
    linarith
  have hA : v a ρ (aeval z L / z ^ m) ≤ v a ρ (algebraMap _ F (M * s0⁻¹ ^ m)) := by
    rw [div_eq_mul_inv, ← inv_pow]
    simp only [map_mul, map_pow]
    refine mul_le_mul' (hM _ hw.1 hw.2.1 hz1Impl) ?_
    by_cases hm0 : m = 0
    · simp [hm0]
    · apply pow_le_pow_left'
      have hzi : v a ρ z⁻¹ = v a ρ (algebraMap _ F s⁻¹) := by
        rw [Valuation.map_inv, hz, map_inv₀, Valuation.map_inv]
      rw [hzi, vle, norm_inv, norm_inv]
      exact inv_anti₀ (norm_pos_iff.mpr hs0) ((hPadicAlgCl_43 hm0).trans (hs ▸ hr1))
  calc v a ρ x = v a ρ ((x - aeval z L / z ^ m) + aeval z L / z ^ m) := by rw [sub_add_cancel]
    _ ≤ max (v a ρ (x - aeval z L / z ^ m)) (v a ρ (aeval z L / z ^ m)) :=
        Valuation.map_add _ _ _
    _ ≤ v a ρ (algebraMap _ F C) := by
        refine max_le ((hL a ρ ha hr1 hr2Impl).trans ((vle _ _).mpr ?_))
          (hA.trans ((vle _ _).mpr ?_))
        · rw [hC]; exact le_max_right _ _
        · rw [hC]; exact le_max_left _ _

theorem aevalValuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {r1 r2 : ℝ} {x : F}
    (h : ∀ ε : PadicAlgCl p, ε ≠ 0 → ∃ y, PadicAlgClMaxCondition z c v r1 r2 y ∧ ∀ a ρ, IntegralIdentityLogCondition c a ρ →
      r1 ≤ max ‖a‖ ‖ρ‖ → max ‖a‖ ‖ρ‖ ≤ r2 → v a ρ (x - y) ≤ v a ρ (algebraMap _ F ε)) :
    PadicAlgClMaxCondition z c v r1 r2 x := by
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := h ε hε
  obtain ⟨L, m, hm, hL⟩ := hy ε hε
  refine ⟨L, m, hm, fun a ρ ha h1 h2 => ?_⟩
  have : x - aeval z L / z ^ m = (x - y) + (y - aeval z L / z ^ m) := by ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le (hxy a ρ ha h1 h2) (hL a ρ ha h1 h2))

theorem algebraMapInProof_95 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {r1 r2 : ℝ} (t : PadicAlgCl p) :
    PadicAlgClMaxCondition z c v r1 r2 (algebraMap _ F t) := by
  intro ε _
  refine ⟨C t, 0, fun _ => rfl, fun a ρ _ _ _ => ?_⟩
  simp

theorem padicAlgCl_18 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {r1 r2 : ℝ} :
    PadicAlgClMaxCondition z c v r1 r2 z := by
  intro ε _
  refine ⟨X, 0, fun _ => rfl, fun a ρ _ _ _ => ?_⟩
  simp

theorem absurdNe {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {r1 r2 : ℝ} (hr : 0 < r1) :
    PadicAlgClMaxCondition z c v r1 r2 z⁻¹ := by
  intro ε _
  refine ⟨1, 1, fun h => absurd h hr.ne', fun a ρ _ _ _ => ?_⟩
  simp

theorem aevalInProof_71 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {r1 r2 : ℝ} (hz : z ≠ 0) {x y : F}
    (hx : PadicAlgClMaxCondition z c v r1 r2 x) (hy : PadicAlgClMaxCondition z c v r1 r2 y) :
    PadicAlgClMaxCondition z c v r1 r2 (x + y) := by
  intro ε hε
  obtain ⟨L1, m1, hm1, h1⟩ := hx ε hε
  obtain ⟨L2, prodEqMul, hm2Impl, h2⟩ := hy ε hε
  refine ⟨L1 * X ^ prodEqMul + L2 * X ^ m1, m1 + prodEqMul, fun h => by rw [hm1 h, hm2Impl h],
    fun a ρ ha hr1 hr2Impl => ?_⟩
  have : x + y - aeval z (L1 * X ^ prodEqMul + L2 * X ^ m1) / z ^ (m1 + prodEqMul) =
      (x - aeval z L1 / z ^ m1) + (y - aeval z L2 / z ^ prodEqMul) := by
    simp only [map_add, map_mul, map_pow, aeval_X]
    field_simp
    ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le (h1 a ρ ha hr1 hr2Impl) (h2 a ρ ha hr1 hr2Impl))

theorem submoduleMatrixPadicAlgCl {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) {r1 r2 : ℝ} (h1 : 0 ≤ r1)
    (h2 : r2 < 1) {x y : F} (hx : PadicAlgClMaxCondition z c v r1 r2 x)
    (hy : PadicAlgClMaxCondition z c v r1 r2 y) : PadicAlgClMaxCondition z c v r1 r2 (x * y) := by
  intro ε hε
  obtain ⟨EncArrTopEncData, hLogHeight_16, hValueNonneg_34⟩ := maxLeAlgebraMap hvImpl h1 h2 hx
  obtain ⟨submoduleMatrix_23, hSubmoduleMatrix_6, hboundInProof⟩ := maxLeAlgebraMap hvImpl h1 h2 hy
  obtain ⟨e, he0, he1, hELeMul⟩ : ∃ e : PadicAlgCl p, e ≠ 0 ∧ ‖e‖ ≤ 1 ∧ ‖e‖ ≤ ‖ε‖ := by
    by_cases h : ‖ε‖ ≤ 1
    · exact ⟨ε, hε, h, le_rfl⟩
    · exact ⟨1, one_ne_zero, by rw [norm_one], by rw [norm_one]; exact le_of_not_ge h⟩
  have hLogHeight_3 : 0 < ‖EncArrTopEncData‖ := by linarith
  have hSubmoduleMatrixIdentity_99 : 0 < ‖submoduleMatrix_23‖ := by linarith
  have hValueNonneg : e / (EncArrTopEncData * submoduleMatrix_23) ≠ 0 :=
    div_ne_zero he0 (mul_ne_zero (norm_pos_iff.mp hLogHeight_3) (norm_pos_iff.mp hSubmoduleMatrixIdentity_99))
  have hNatDegreeIdentity_20 : ‖e / (EncArrTopEncData * submoduleMatrix_23)‖ = ‖e‖ / (‖EncArrTopEncData‖ * ‖submoduleMatrix_23‖) := by rw [norm_div, norm_mul]
  have hMinpoly : ‖e / (EncArrTopEncData * submoduleMatrix_23)‖ ≤ ‖submoduleMatrix_23‖ := by
    rw [hNatDegreeIdentity_20, div_le_iff₀ (mul_pos hLogHeight_3 hSubmoduleMatrixIdentity_99)]
    exact he1.trans (one_le_mul_of_one_le_of_one_le hSubmoduleMatrix_6
      (one_le_mul_of_one_le_of_one_le hLogHeight_16 hSubmoduleMatrix_6))
  have hDistEqTransLe : ‖EncArrTopEncData * (e / (EncArrTopEncData * submoduleMatrix_23))‖ ≤ ‖ε‖ := by
    rw [norm_mul, hNatDegreeIdentity_20]
    calc ‖EncArrTopEncData‖ * (‖e‖ / (‖EncArrTopEncData‖ * ‖submoduleMatrix_23‖)) = ‖e‖ / ‖submoduleMatrix_23‖ := by field_simp
      _ ≤ ‖e‖ := div_le_self (norm_nonneg _) hSubmoduleMatrix_6
      _ ≤ ‖ε‖ := hELeMul
  have hSubmoduleMatrixEqBy_7 : ‖e / (EncArrTopEncData * submoduleMatrix_23) * submoduleMatrix_23‖ ≤ ‖ε‖ := by
    rw [norm_mul, hNatDegreeIdentity_20]
    calc ‖e‖ / (‖EncArrTopEncData‖ * ‖submoduleMatrix_23‖) * ‖submoduleMatrix_23‖ = ‖e‖ / ‖EncArrTopEncData‖ := by field_simp
      _ ≤ ‖e‖ := div_le_self (norm_nonneg _) hLogHeight_16
      _ ≤ ‖ε‖ := hELeMul
  obtain ⟨L1, m1, hm1, hL1Impl⟩ := hx (e / (EncArrTopEncData * submoduleMatrix_23)) hValueNonneg
  obtain ⟨L2, prodEqMul, hm2Impl, hL2⟩ := hy (e / (EncArrTopEncData * submoduleMatrix_23)) hValueNonneg
  refine ⟨L1 * L2, m1 + prodEqMul, fun h => by rw [hm1 h, hm2Impl h], fun a ρ ha hr1 hr2Impl => ?_⟩
  have hw := hvImpl a ρ ha
  have vle := algebraMapIffNorm_5 hw.1 hw.2.1
  have hAB : aeval z (L1 * L2) / z ^ (m1 + prodEqMul) =
      (aeval z L1 / z ^ m1) * (aeval z L2 / z ^ prodEqMul) := by
    rw [map_mul, pow_add, mul_div_mul_comm]
  have hB : v a ρ (aeval z L2 / z ^ prodEqMul) ≤ v a ρ (algebraMap _ F submoduleMatrix_23) := by
    have : aeval z L2 / z ^ prodEqMul = y - (y - aeval z L2 / z ^ prodEqMul) := by ring
    rw [this]
    exact (Valuation.map_sub _ _ _).trans (max_le (hboundInProof a ρ ha hr1 hr2Impl)
      ((hL2 a ρ ha hr1 hr2Impl).trans ((vle _ _).mpr hMinpoly)))
  rw [hAB, show x * y - (aeval z L1 / z ^ m1) * (aeval z L2 / z ^ prodEqMul) =
    x * (y - aeval z L2 / z ^ prodEqMul) + (x - aeval z L1 / z ^ m1) * (aeval z L2 / z ^ prodEqMul) by ring]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    refine (mul_le_mul' (hValueNonneg_34 a ρ ha hr1 hr2Impl) (hL2 a ρ ha hr1 hr2Impl)).trans ?_
    refine (?_ : _ = v a ρ (algebraMap _ F (EncArrTopEncData * (e / (EncArrTopEncData * submoduleMatrix_23))))).trans_le
      ((vle _ _).mpr hDistEqTransLe)
    simp only [map_mul]
  · rw [map_mul]
    refine (mul_le_mul' (hL1Impl a ρ ha hr1 hr2Impl) hB).trans ?_
    refine (?_ : _ = v a ρ (algebraMap _ F (e / (EncArrTopEncData * submoduleMatrix_23) * submoduleMatrix_23))).trans_le
      ((vle _ _).mpr hSubmoduleMatrixEqBy_7)
    simp only [map_mul]

theorem algebraMapSucc_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) {r1 r2 : ℝ} (h1 : 0 ≤ r1)
    (h2 : r2 < 1) {x : F} (hx : PadicAlgClMaxCondition z c v r1 r2 x) (n : ℕ) :
    PadicAlgClMaxCondition z c v r1 r2 (x ^ n) := by
  induction n with
  | zero => simpa using algebraMapInProof_95 (z := z) (c := c) (v := v) (r1 := r1) (r2 := r2) 1
  | succ n ih => rw [pow_succ]; exact submoduleMatrixPadicAlgCl hvImpl h1 h2 ih hx

theorem algebraMapInProof_65 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) {r1 r2 : ℝ} (h1 : 0 ≤ r1)
    (h2 : r2 < 1) (γ : PadicAlgCl p) (hγ : ‖γ‖ < r1) :
    PadicAlgClMaxCondition z c v r1 r2 (z - algebraMap _ F γ)⁻¹ := by
  have hr1 : 0 < r1 := lt_of_le_of_lt (norm_nonneg _) hγ
  have hz0Impl : z ≠ 0 := fun h => hE.free (by rw [h]; exact isAlgebraic_zero)
  have hAlgebraMapDistinct_8 : z - algebraMap _ F γ ≠ 0 :=
    sub_ne_zero.mpr fun h => hE.free (by rw [h]; exact isAlgebraic_algebraMap γ)
  have hidImpl : ∀ N : ℕ, (z - algebraMap _ F γ)⁻¹ -
      ∑ k ∈ Finset.range N, algebraMap _ F (γ ^ k) * z⁻¹ ^ (k + 1) =
      algebraMap _ F γ ^ N * z⁻¹ ^ N * (z - algebraMap _ F γ)⁻¹ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have key : (z - algebraMap _ F γ)⁻¹ - z⁻¹ =
          algebraMap _ F γ * z⁻¹ * (z - algebraMap _ F γ)⁻¹ := by
        rw [inv_sub_inv hAlgebraMapDistinct_8 hz0Impl, div_eq_mul_inv, mul_inv]
        ring
      rw [Finset.sum_range_succ, ← sub_sub, ih, map_pow]
      linear_combination (algebraMap _ F γ ^ N * z⁻¹ ^ N) * key
  apply aevalValuation
  intro ε hε
  have hq : ‖γ‖ / r1 < 1 := (div_lt_one hr1).mpr hγ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (mul_pos (norm_pos_iff.mpr hε) hr1) hq
  refine ⟨∑ k ∈ Finset.range N, algebraMap _ F (γ ^ k) * z⁻¹ ^ (k + 1), ?_,
    fun a ρ ha hFinrankIdentity_2 hDimEqSizeDim => ?_⟩
  · apply Finset.sum_induction _ (PadicAlgClMaxCondition z c v r1 r2)
    · intro x y hx hy
      exact aevalInProof_71 hz0Impl hx hy
    · simpa using algebraMapInProof_95 (z := z) (c := c) (v := v) (r1 := r1) (r2 := r2) 0
    · intro k _
      exact submoduleMatrixPadicAlgCl hvImpl h1 h2 (algebraMapInProof_95 _)
        (algebraMapSucc_2 hvImpl h1 h2 (absurdNe hr1) _)
  · have hw := hvImpl a ρ ha
    have vle := algebraMapIffNorm_5 hw.1 hw.2.1
    obtain ⟨s, hs, hValuationEqOne_3⟩ := normEqMax_4 hw ha.2.1
    obtain ⟨u, hu, hvu⟩ := normEqMax_8 hw ha.2.1 γ
    have key : max ‖a - γ‖ ‖ρ‖ = max ‖a‖ ‖ρ‖ := by
      rcases lt_or_ge ‖γ‖ ‖a‖ with h | h
      · have : ‖a - γ‖ = ‖a‖ := by
          rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
            (by rw [norm_neg]; exact ne_of_gt h), norm_neg, max_eq_left h.le]
        rw [this]
      · have hle : ‖a - γ‖ ≤ ‖γ‖ := by
          rw [sub_eq_add_neg]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans
            (by rw [norm_neg]; exact max_le h le_rfl)
        have hρ : ‖γ‖ < ‖ρ‖ := by
          rcases le_total ‖a‖ ‖ρ‖ with h' | h'
          · rw [max_eq_right h'] at hFinrankIdentity_2
            linarith
          · rw [max_eq_left h'] at hFinrankIdentity_2
            linarith
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    rw [hidImpl N]
    have hvalImpl : v a ρ (algebraMap _ F γ ^ N * z⁻¹ ^ N * (z - algebraMap _ F γ)⁻¹) =
        v a ρ (algebraMap _ F (γ ^ N * s⁻¹ ^ N * u⁻¹)) := by
      simp only [map_mul, map_pow, map_inv₀, hValuationEqOne_3, hvu]
    rw [hvalImpl, vle, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, norm_inv, hs, hu, key]
    have hIdealEqPosOfNeZero : 0 < max ‖a‖ ‖ρ‖ := lt_of_lt_of_le hr1 hFinrankIdentity_2
    calc ‖γ‖ ^ N * (max ‖a‖ ‖ρ‖)⁻¹ ^ N * (max ‖a‖ ‖ρ‖)⁻¹ ≤ ‖γ‖ ^ N * r1⁻¹ ^ N * r1⁻¹ := by
          gcongr
      _ = (‖γ‖ / r1) ^ N / r1 := by rw [div_pow]; simp only [div_eq_mul_inv, inv_pow]
      _ ≤ ‖ε‖ := by rw [div_le_iff₀ hr1]; exact hN.le

theorem algebraMapInProof_98 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) {r1 r2 : ℝ} (h1 : 0 ≤ r1)
    (h12 : r1 ≤ r2) (h2 : r2 < 1) (γ : PadicAlgCl p) (hγ : r2 < ‖γ‖) :
    PadicAlgClMaxCondition z c v r1 r2 (z - algebraMap _ F γ)⁻¹ := by
  have hValueNonneg_24 : 0 < ‖γ‖ := by linarith
  have hGamDistinct : γ ≠ 0 := norm_pos_iff.mp hValueNonneg_24
  have hz0Impl : z ≠ 0 := fun h => hE.free (by rw [h]; exact isAlgebraic_zero)
  have hAlgebraMapDistinct_8 : z - algebraMap _ F γ ≠ 0 :=
    sub_ne_zero.mpr fun h => hE.free (by rw [h]; exact isAlgebraic_algebraMap γ)
  have hAlgebraMapNeRoot_12 : algebraMap (PadicAlgCl p) F γ ≠ 0 := (_root_.map_ne_zero _).mpr hGamDistinct
  have hidImpl : ∀ N : ℕ, (z - algebraMap _ F γ)⁻¹ -
      ∑ k ∈ Finset.range N, algebraMap _ F (-(γ⁻¹ ^ (k + 1))) * z ^ k =
      z ^ N * algebraMap _ F γ⁻¹ ^ N * (z - algebraMap _ F γ)⁻¹ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have key : (z - algebraMap _ F γ)⁻¹ + (algebraMap _ F γ)⁻¹ =
          z * (algebraMap _ F γ)⁻¹ * (z - algebraMap _ F γ)⁻¹ := by
        rw [inv_add_inv hAlgebraMapDistinct_8 hAlgebraMapNeRoot_12, div_eq_mul_inv, mul_inv]
        ring
      rw [Finset.sum_range_succ, ← sub_sub, ih]
      simp only [map_neg, map_pow, map_inv₀]
      linear_combination (z ^ N * (algebraMap _ F γ)⁻¹ ^ N) * key
  apply aevalValuation
  intro ε hε
  have hq : r2 / ‖γ‖ < 1 := (div_lt_one hValueNonneg_24).mpr hγ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (mul_pos (norm_pos_iff.mpr hε) hValueNonneg_24) hq
  refine ⟨∑ k ∈ Finset.range N, algebraMap _ F (-(γ⁻¹ ^ (k + 1))) * z ^ k, ?_,
    fun a ρ ha hFinrankIdentity_2 hDimEqSizeDim => ?_⟩
  · apply Finset.sum_induction _ (PadicAlgClMaxCondition z c v r1 r2)
    · intro x y hx hy
      exact aevalInProof_71 hz0Impl hx hy
    · simpa using algebraMapInProof_95 (z := z) (c := c) (v := v) (r1 := r1) (r2 := r2) 0
    · intro k _
      exact submoduleMatrixPadicAlgCl hvImpl h1 h2 (algebraMapInProof_95 _)
        (algebraMapSucc_2 hvImpl h1 h2 padicAlgCl_18 _)
  · have hw := hvImpl a ρ ha
    have vle := algebraMapIffNorm_5 hw.1 hw.2.1
    obtain ⟨s, hs, hValuationEqOne_3⟩ := normEqMax_4 hw ha.2.1
    obtain ⟨u, hu, hvu⟩ := normEqMax_8 hw ha.2.1 γ
    have ha' : ‖a‖ < ‖γ‖ := lt_of_le_of_lt ((le_max_left _ _).trans hDimEqSizeDim) hγ
    have hLamBound_4 : ‖ρ‖ < ‖γ‖ := lt_of_le_of_lt ((le_max_right _ _).trans hDimEqSizeDim) hγ
    have key : max ‖a - γ‖ ‖ρ‖ = ‖γ‖ := by
      have : ‖a - γ‖ = ‖γ‖ := by
        rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
          (by rw [norm_neg]; exact ne_of_lt ha'), norm_neg, max_eq_right ha'.le]
      rw [this, max_eq_left hLamBound_4.le]
    rw [hidImpl N]
    have hvalImpl : v a ρ (z ^ N * algebraMap _ F γ⁻¹ ^ N * (z - algebraMap _ F γ)⁻¹) =
        v a ρ (algebraMap _ F (s ^ N * γ⁻¹ ^ N * u⁻¹)) := by
      simp only [map_mul, map_pow, map_inv₀, hValuationEqOne_3, hvu]
    rw [hvalImpl, vle, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, norm_inv, hu, key]
    calc ‖s‖ ^ N * ‖γ‖⁻¹ ^ N * ‖γ‖⁻¹ ≤ r2 ^ N * ‖γ‖⁻¹ ^ N * ‖γ‖⁻¹ := by
          gcongr
          rw [hs]
          exact hDimEqSizeDim
      _ = (r2 / ‖γ‖) ^ N / ‖γ‖ := by rw [div_pow]; simp only [div_eq_mul_inv, inv_pow]
      _ ≤ ‖ε‖ := by rw [div_le_iff₀ hValueNonneg_24]; exact hN.le

theorem padicAlgClAlgebraMap_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1) :
    (∀ t : PadicAlgCl p, PadicAlgClMaxCondition z c v r1 r2 (algebraMap _ F t)) ∧ PadicAlgClMaxCondition z c v r1 r2 z ∧
    (0 < r1 → PadicAlgClMaxCondition z c v r1 r2 z⁻¹) ∧
    (∀ γ : PadicAlgCl p, ‖γ‖ < r1 ∨ r2 < ‖γ‖ → PadicAlgClMaxCondition z c v r1 r2 (z - algebraMap _ F γ)⁻¹) ∧
    (∀ x y : F, PadicAlgClMaxCondition z c v r1 r2 x → PadicAlgClMaxCondition z c v r1 r2 y → PadicAlgClMaxCondition z c v r1 r2 (x + y)) ∧
    ∀ x y : F, PadicAlgClMaxCondition z c v r1 r2 x → PadicAlgClMaxCondition z c v r1 r2 y → PadicAlgClMaxCondition z c v r1 r2 (x * y) := by
  have hz0Impl : z ≠ 0 := fun h => hE.free (by rw [h]; exact isAlgebraic_zero)
  refine ⟨fun t => algebraMapInProof_95 t, padicAlgCl_18, fun hr => absurdNe hr,
    fun γ hγ => ?_, fun x y hx hy => aevalInProof_71 hz0Impl hx hy,
    fun x y hx hy => submoduleMatrixPadicAlgCl hvImpl h1 h2 hx hy⟩
  rcases hγ with hγ | hγ
  · exact algebraMapInProof_65 hE hvImpl h1 h2 γ hγ
  · exact algebraMapInProof_98 hE hvImpl h1 h12 h2 γ hγ

theorem withZeroNeZeroIffExistsLe_8 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : logLeNatAbs γ ≤ logLeNatAbs δ)
    (h2 : primrecSucc γ = 0) (h3 : primrecSucc δ = 0) : γ ≤ δ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  have hLogLeLx : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [logLeNatAbs]
  have hLogBound_51 : logLeNatAbs (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by
    simp [logLeNatAbs]
  have subringIdentity_59 : primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [primrecSucc]
  have hPrimrecSuccEqZero_6 : primrecSucc (y : Γ) = -(ofLex (Multiplicative.toAdd y)).2 := by
    simp [primrecSucc]
  rw [hLogLeLx, hLogBound_51] at h1
  rw [subringIdentity_59, neg_eq_zero] at h2
  rw [hPrimrecSuccEqZero_6, neg_eq_zero] at h3
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h1.lt_or_eq with h | h
  · left
    exact h
  · right
    exact ⟨h, by simp [h2, h3]⟩

theorem algebraMapBound_45 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w w' : Valuation F Γ} (hw : ∀ g, primrecSucc (w g) = 0)
    (hwl : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖)
    (hw' : ∀ g, primrecSucc (w' g) = 0)
    (padicAlgClAlgebraMap_3 : ∀ t : PadicAlgCl p, logLeNatAbs (w' (algebraMap _ F t)) = Real.log ‖t‖)
    {t t' : PadicAlgCl p} (h : ‖t‖ ≤ ‖t'‖) :
    w (algebraMap _ F t) ≤ w' (algebraMap _ F t') := by
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero]
    exact zero_le
  have ht' : t' ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact ht (norm_le_zero_iff.mp h)
  apply withZeroNeZeroIffExistsLe_8 ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht))
    ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht')) _ (hw _) (hw' _)
  rw [hwl, padicAlgClAlgebraMap_3]
  exact Real.log_le_log (norm_pos_iff.mpr ht) h

theorem aevalEqTaylor {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a s w) (hs : s ≠ 0) (L : (PadicAlgCl p)[X]) :
    w (aeval z L) = ((taylor a L).comp (C s * X)).support.sup
      fun n => w (algebraMap _ F (((taylor a L).comp (C s * X)).coeff n)) := by
  have hs' : algebraMap _ F s ≠ 0 := (_root_.map_ne_zero _).mpr hs
  have key : aeval ((z - algebraMap _ F a) / algebraMap _ F s) ((taylor a L).comp (C s * X)) =
      aeval z L := by
    rw [Polynomial.aeval_comp, taylor_apply, Polynomial.aeval_comp]
    congr 1
    simp only [map_add, map_mul, aeval_C, aeval_X]
    field_simp
    ring_nf
  rw [← key, hw.2.2.1]

theorem aevalBound_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a σ ρ : PadicAlgCl p} {w w' : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a σ w) (hw' : MvPolynomialCardCondition_27 z η a ρ w') (hσ : σ ≠ 0) (hρ : ρ ≠ 0)
    (h : ‖σ‖ ≤ ‖ρ‖) (L : (PadicAlgCl p)[X]) : w (aeval z L) ≤ w' (aeval z L) := by
  rw [aevalEqTaylor hw hσ, aevalEqTaylor hw' hρ]
  apply Finset.sup_le
  intro n hn
  rw [Polynomial.mem_support_iff, comp_C_mul_X_coeff] at hn
  have hT : (taylor a L).coeff n ≠ 0 := left_ne_zero_of_mul hn
  have hn' : n ∈ ((taylor a L).comp (C ρ * X)).support := by
    rw [Polynomial.mem_support_iff, comp_C_mul_X_coeff]
    exact mul_ne_zero hT (pow_ne_zero _ hρ)
  refine le_trans ?_ (Finset.le_sup hn')
  apply algebraMapBound_45 hw.1 hw.2.1 hw'.1 hw'.2.1
  rw [comp_C_mul_X_coeff, comp_C_mul_X_coeff, norm_mul, norm_mul, norm_pow, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h n) (norm_nonneg _)

theorem algebraMapIdentity_477 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a s w) (hs : s ≠ 0) (ha : a ≠ 0) (h : ‖s‖ ≤ ‖a‖) :
    w z = w (algebraMap _ F a) := by
  have e := aevalEqTaylor hw hs X
  rw [aeval_X] at e
  rw [e]
  apply le_antisymm
  · apply Finset.sup_le
    intro n _
    apply algebraMapBound_45 hw.1 hw.2.1 hw.1 hw.2.1
    rw [comp_C_mul_X_coeff, taylor_X]
    rcases n with _ | _ | n
    · simp
    · simpa using h
    · simp [coeff_X]
  · have h0 : 0 ∈ ((taylor a (X : (PadicAlgCl p)[X])).comp (C s * X)).support := by
      rw [Polynomial.mem_support_iff, comp_C_mul_X_coeff, taylor_X]
      simpa using ha
    refine le_trans ?_ (Finset.le_sup h0)
    apply algebraMapBound_45 hw.1 hw.2.1 hw.1 hw.2.1
    rw [comp_C_mul_X_coeff, taylor_X]
    simp

theorem aevalBound_11 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (L : (PadicAlgCl p)[X]) (m : ℕ) {a σ ρ : PadicAlgCl p} (hσ : IntegralIdentityLogCondition c a σ) (hρ : IntegralIdentityLogCondition c a ρ)
    (hNormBound_2 : ‖σ‖ ≤ ‖ρ‖) (hm : m = 0 ∨ ‖ρ‖ ≤ ‖a‖) :
    v a σ (aeval z L / z ^ m) ≤ v a ρ (aeval z L / z ^ m) := by
  have algebraMapInProof_146 : σ ≠ 0 := hσ.2.1
  have kInProof : ρ ≠ 0 := hρ.2.1
  have hRepr := hvImpl a σ hσ
  have hLe_83 := hvImpl a ρ hρ
  have hL := aevalBound_7 hRepr hLe_83 algebraMapInProof_146 kInProof hNormBound_2 L
  have hz : v a σ (z ^ m) = v a ρ (z ^ m) := by
    rcases hm with rfl | hm
    · simp
    have ha : a ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hm
      exact kInProof (norm_le_zero_iff.mp hm)
    rw [map_pow, map_pow, algebraMapIdentity_477 hRepr algebraMapInProof_146 ha (hNormBound_2.trans hm),
      algebraMapIdentity_477 hLe_83 kInProof ha hm]
    congr 1
    exact le_antisymm (algebraMapBound_45 hRepr.1 hRepr.2.1 hLe_83.1 hLe_83.2.1 le_rfl)
      (algebraMapBound_45 hLe_83.1 hLe_83.2.1 hRepr.1 hRepr.2.1 le_rfl)
  rw [map_div₀, map_div₀, hz, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left hL _

theorem iffWithZeroNeZeroIffExists_2 {γ γ' : Γ} (h0 : γ ≠ 0) (h0Impl : γ' ≠ 0) (subgroupZMod_3 : primrecSucc γ = 0)
    (hPrimrecSuccEqZero_8 : primrecSucc γ' = 0) : γ ≤ γ' ↔ logLeNatAbs γ ≤ logLeNatAbs γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0Impl
  have hl : ∀ x : Multiplicative (ℝ ×ₗ ℤ), logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    intro x
    simp [logLeNatAbs]
  have ho : ∀ x : Multiplicative (ℝ ×ₗ ℤ), primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    intro x
    simp [primrecSucc]
  rw [ho, neg_eq_zero] at subgroupZMod_3 hPrimrecSuccEqZero_8
  rw [hl, hl, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by simp [subgroupZMod_3, hPrimrecSuccEqZero_8]⟩

theorem leAntisymmH0Eq {γ γ' : Γ} (h0 : γ ≠ 0) (h0Impl : γ' ≠ 0) (subgroupZMod_3 : primrecSucc γ = 0)
    (hPrimrecSuccEqZero_8 : primrecSucc γ' = 0) (hl : logLeNatAbs γ = logLeNatAbs γ') : γ = γ' :=
  le_antisymm ((iffWithZeroNeZeroIffExists_2 h0 h0Impl subgroupZMod_3 hPrimrecSuccEqZero_8).2 hl.le)
    ((iffWithZeroNeZeroIffExists_2 h0Impl h0 hPrimrecSuccEqZero_8 subgroupZMod_3).2 hl.ge)

theorem normIffAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w : Valuation F Γ} (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0)
    (hlg : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖) (t t' : PadicAlgCl p) :
    ‖t‖ ≤ ‖t'‖ ↔ w (algebraMap _ F t) ≤ w (algebraMap _ F t') := by
  by_cases ht : t = 0
  · rw [ht, norm_zero, map_zero, map_zero]
    exact iff_of_true (norm_nonneg _) zero_le'
  have hw : w (algebraMap _ F t) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht)
  by_cases ht' : t' = 0
  · rw [ht', norm_zero, map_zero, map_zero]
    exact iff_of_false (not_le.mpr (norm_pos_iff.mpr ht)) (not_le.mpr (zero_lt_iff.mpr hw))
  rw [iffWithZeroNeZeroIffExists_2 hw ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht'))
    (subgroupZMod_3 _) (subgroupZMod_3 _), hlg, hlg]
  exact (Real.log_le_log_iff (norm_pos_iff.mpr ht) (norm_pos_iff.mpr ht')).symm

theorem algebraMapBound_35 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (hρ : ρ ≠ 0) (β : PadicAlgCl p) :
    w (algebraMap _ F ρ) ≤ w (z - algebraMap _ F β) ∧
      w (algebraMap _ F (a - β)) ≤ w (z - algebraMap _ F β) := by
  have e := hw.2.2.1 (C ρ * X + C (a - β))
  have hLamBound_4 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).mpr hρ
  have h : aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) (C ρ * X + C (a - β)) =
      z - algebraMap _ F β := by
    have h2 : algebraMap (PadicAlgCl p) F ρ * ((z - algebraMap _ F a) / algebraMap _ F ρ) =
        z - algebraMap _ F a := by
      field_simp
    rw [map_add, map_mul, aeval_C, aeval_X, aeval_C, h2, map_sub]
    ring
  rw [h] at e
  rw [e]
  constructor
  · have hm : 1 ∈ (C ρ * X + C (a - β)).support := by
      rw [Polynomial.mem_support_iff]
      simp [hρ]
    have := Finset.le_sup (f := fun n => w (algebraMap _ F ((C ρ * X + C (a - β)).coeff n))) hm
    simpa using this
  · by_cases hab : a - β = 0
    · rw [hab, map_zero, map_zero]
      exact zero_le'
    · have hm : 0 ∈ (C ρ * X + C (a - β)).support := by
        rw [Polynomial.mem_support_iff]
        simp [hab]
      have := Finset.le_sup (f := fun n => w (algebraMap _ F ((C ρ * X + C (a - β)).coeff n))) hm
      simpa using this

theorem aevalLeOne_11 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {w : Valuation F Γ} (hz : w z ≤ 1)
    (hc : ∀ t : PadicAlgCl p, w (algebraMap _ F t) ≤ 1) (M : (PadicAlgCl p)[X]) :
    w (aeval z M) ≤ 1 := by
  refine Polynomial.induction_on M ?_ ?_ ?_
  · intro a
    rw [aeval_C]
    exact hc a
  · intro P Q hP hQ
    rw [map_add]
    exact (w.map_add _ _).trans (max_le hP hQ)
  · intro n a h
    have e : aeval z (C a * X ^ (n + 1)) = aeval z (C a * X ^ n) * z := by
      simp [pow_succ, mul_assoc]
    rw [e, map_mul]
    calc _ ≤ (1 : Γ) * 1 := mul_le_mul' h hz
      _ = 1 := one_mul 1

theorem padicAlgClEqEval {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} (hz : z ≠ 0) (β : PadicAlgCl p) (L : (PadicAlgCl p)[X])
    (m : ℕ) (hm : β ≠ 0 ∨ m = 0) :
    ∃ M : (PadicAlgCl p)[X], ∃ t : PadicAlgCl p, t = L.eval β / β ^ m ∧
      (z - algebraMap _ F β) * (aeval z M / z ^ m) = aeval z L / z ^ m - algebraMap _ F t := by
  have hb : β ^ m ≠ 0 := by
    rcases hm with h | h
    · exact pow_ne_zero _ h
    · rw [h, pow_zero]
      exact one_ne_zero
  have oneLeExpExp : (L - C (L.eval β / β ^ m) * X ^ m).IsRoot β := by
    simp [IsRoot, hb]
  refine ⟨(L - C (L.eval β / β ^ m) * X ^ m) /ₘ (X - C β), L.eval β / β ^ m, rfl, ?_⟩
  have e := congrArg (aeval z) (mul_divByMonic_eq_iff_isRoot.mpr oneLeExpExp)
  rw [map_mul, map_sub, map_sub, map_mul, aeval_X, aeval_C, aeval_C, map_pow, aeval_X] at e
  rw [← mul_div_assoc, e, sub_div, mul_div_assoc, div_self (pow_ne_zero _ hz), mul_one]

theorem normEqMax_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) (L : (PadicAlgCl p)[X]) (m : ℕ)
    {r2 : ℝ} (h2 : r2 < 1) {a ρ : PadicAlgCl p} (hρ : IntegralIdentityLogCondition c a ρ) (hr2Impl : max ‖a‖ ‖ρ‖ ≤ r2) :
    ∃ s, IntegralIdentityLogCondition c 0 s ∧ ‖s‖ = max ‖a‖ ‖ρ‖ ∧
      v a ρ (aeval z L / z ^ m) ≤ v 0 s (aeval z L / z ^ m) := by
  rcases le_or_gt ‖a‖ ‖ρ‖ with h | h
  · have hA : IntegralIdentityLogCondition c 0 ρ := by
      refine ⟨Or.inr rfl, hρ.2.1, hρ.2.2.1, ?_⟩
      rw [norm_zero, max_eq_right (norm_nonneg _)]
      have := hρ.2.2.2
      rwa [max_eq_right h] at this
    refine ⟨ρ, hA, (max_eq_right h).symm, ?_⟩
    rw [wIdentity_52 hE hρ hA rfl (by rw [sub_zero]; exact h) (hvImpl a ρ hρ) (hvImpl 0 ρ hA)]
  · have ha0 : a ≠ 0 := by
      rintro rfl
      rw [norm_zero] at h
      exact (not_lt.mpr (norm_nonneg ρ)) h
    have hmxImpl : max ‖a‖ ‖ρ‖ = ‖a‖ := max_eq_left h.le
    have hca : ‖c‖ < ‖a‖ := by
      have := hρ.2.2.2
      rwa [hmxImpl] at this
    have ha1Impl : ‖a‖ < 1 := lt_of_le_of_lt (by rw [← hmxImpl]; exact hr2Impl) h2
    have hAa : IntegralIdentityLogCondition c a a := ⟨hρ.1, ha0, ha1Impl, by rw [max_self]; exact hca⟩
    have hA0Impl : IntegralIdentityLogCondition c 0 a :=
      ⟨Or.inr rfl, ha0, ha1Impl, by rw [norm_zero, max_eq_right (norm_nonneg _)]; exact hca⟩
    refine ⟨a, hA0Impl, hmxImpl.symm, ?_⟩
    rw [← wIdentity_52 hE hAa hA0Impl rfl (le_of_eq (by rw [sub_zero])) (hvImpl a a hAa) (hvImpl 0 a hA0Impl)]
    exact aevalBound_11 hE hvImpl L m hρ hAa h.le (Or.inr le_rfl)

theorem evalLeNorm_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {u : PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a))
    {β : PadicAlgCl p} (hβ : subalgebraInProof c β) (x : F) (hOneStrictBound_6 : u β x < 1) (L : (PadicAlgCl p)[X]) (m : ℕ)
    (hm : β ≠ 0 ∨ m = 0) (δ : PadicAlgCl p) {μ : ℝ} (hμ : 0 < μ)
    (hL : ∀ σ, IntegralIdentityLogCondition c β σ → ‖σ‖ < μ →
      v β σ (x - aeval z L / z ^ m) ≤ v β σ (algebraMap _ F δ)) :
    ‖L.eval β / β ^ m‖ ≤ ‖δ‖ := by
  have hz : z ≠ 0 := by
    intro h
    exact hE.free (by
      rw [h, ← map_zero (algebraMap (PadicAlgCl p) F)]
      exact isAlgebraic_algebraMap 0)
  obtain ⟨M, t0, ht0Impl, hM⟩ := padicAlgClEqEval hz β L m hm
  rw [← ht0Impl]
  by_cases h0 : t0 = 0
  · rw [h0, norm_zero]
    exact norm_nonneg _
  have hP := (hu β hβ).1
  have submoduleInProof_54 : ∀ t : PadicAlgCl p, t ≠ 0 → u β (algebraMap _ F t) = 1 := fun t ht =>
    oneIdentity_341 ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht)) (hP.1 _)
      (hP.2 t)
  have uc1 : ∀ t : PadicAlgCl p, u β (algebraMap _ F t) ≤ 1 := by
    intro t
    by_cases ht : t = 0
    · rw [ht, map_zero, map_zero]
      exact zero_le'
    · exact (submoduleInProof_54 t ht).le
  have hzb : u β (z - algebraMap _ F β) < 1 := by
    have hNeInProof : u β (z - algebraMap _ F β) ≠ 0 := by
      intro h1
      have := (hu β hβ).2.1
      rw [h1] at this
      simp [primrecSucc] at this
    exact oneStrictBound_94 hNeInProof (hP.1 _) (by rw [(hu β hβ).2.1]; exact one_pos)
  have hz1Impl : u β z ≤ 1 := by
    have e : z = (z - algebraMap _ F β) + algebraMap _ F β := by ring
    rw [e]
    exact ((u β).map_add _ _).trans (max_le hzb.le (uc1 β))
  have hzmImpl : u β (z ^ m) = 1 := by
    rcases hm with hb | hm0
    · have hlt : u β (z - algebraMap _ F β) < u β (algebraMap _ F β) := by
        rw [submoduleInProof_54 β hb]
        exact hzb
      have := (u β).map_add_eq_of_lt_left hlt
      rw [add_sub_cancel] at this
      rw [map_pow, this, submoduleInProof_54 β hb, one_pow]
    · rw [hm0, pow_zero, map_one]
  have hq : u β (aeval z M / z ^ m) ≤ 1 := by
    rw [Valuation.map_div, hzmImpl, div_one]
    exact aevalLeOne_11 hz1Impl uc1 M
  obtain ⟨g, hg⟩ : ∃ g, g = x - aeval z L / z ^ m := ⟨_, rfl⟩
  have hgt : u β (g + algebraMap _ F t0) < 1 := by
    have e : g + algebraMap _ F t0 = x - (z - algebraMap _ F β) * (aeval z M / z ^ m) := by
      rw [hM, hg]
      ring
    rw [e]
    refine lt_of_le_of_lt ((u β).map_sub _ _) (max_lt hOneStrictBound_6 ?_)
    rw [map_mul]
    calc _ ≤ u β (z - algebraMap _ F β) * 1 := mul_le_mul' le_rfl hq
      _ < 1 := by rw [mul_one]; exact hzb
  have hugImpl : u β g = 1 := by
    have h1 : u β (g + algebraMap _ F t0) < u β (algebraMap _ F t0) := by
      rw [submoduleInProof_54 t0 h0]
      exact hgt
    have := (u β).map_sub_eq_of_lt_right h1
    rw [add_sub_cancel_right, submoduleInProof_54 t0 h0] at this
    exact this
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, map_zero] at hugImpl
    exact zero_ne_one hugImpl
  obtain ⟨κ, hκ, r, hr, hvb, hubImpl⟩ := normLtAlgebraMap_4 hE hvImpl hu hβ g hg0
  have subgroupZMod_3 : primrecSucc (u β g) = 0 := by
    rw [hugImpl]
    exact primrecSuccEqZero_10
  rw [subgroupZMod_3, zpow_zero, mul_one] at hvb hubImpl
  have hκ' : algebraMap (PadicAlgCl p) F κ ≠ 0 := (_root_.map_ne_zero _).mpr hκ
  have hOneLeMul_8 : t0 / κ + 1 = 0 := by
    by_contra hNeInProof
    have e : algebraMap _ F (t0 / κ + 1) = (g + algebraMap _ F t0) / algebraMap _ F κ -
        (g / algebraMap _ F κ - 1) := by
      rw [map_add, map_div₀, map_one]
      field_simp
      ring
    have hlt : u β (algebraMap _ F (t0 / κ + 1)) < 1 := by
      rw [e]
      refine lt_of_le_of_lt ((u β).map_sub _ _) (max_lt ?_ hubImpl)
      rw [Valuation.map_div, submoduleInProof_54 κ hκ, div_one]
      exact hgt
    rw [submoduleInProof_54 _ hNeInProof] at hlt
    exact lt_irrefl _ hlt
  have mulIdentity_19 : ‖t0‖ = ‖κ‖ := by
    have e : t0 = -κ := by
      field_simp at hOneLeMul_8
      linear_combination hOneLeMul_8
    rw [e, norm_neg]
  obtain ⟨σ, algebraMapInProof_146, hσ⟩ :=
    NormedField.exists_norm_lt (PadicAlgCl p) (lt_min hr (lt_min hμ one_pos))
  have hHahnSeriesDistinct : σ ≠ 0 := norm_pos_iff.mp algebraMapInProof_146
  have hA : IntegralIdentityLogCondition c β σ := by
    refine ⟨Or.inl hβ, hHahnSeriesDistinct, lt_of_lt_of_le hσ ((min_le_right _ _).trans (min_le_right _ _)), ?_⟩
    rcases hβ.2 with hc | hc
    · rw [hc, norm_zero]
      exact lt_max_of_lt_right algebraMapInProof_146
    · exact lt_max_of_lt_left hc
  have h1 := hvb σ hA (lt_of_lt_of_le hσ (min_le_left _ _))
  have h2 := hL σ hA (lt_of_lt_of_le hσ ((min_le_right _ _).trans (min_le_left _ _)))
  rw [← hg] at h2
  have hw := hvImpl β σ hA
  have e1 : v β σ (g / algebraMap _ F κ) = 1 := by
    have := (v β σ).map_add_eq_of_lt_right (x := g / algebraMap _ F κ - 1) (y := 1)
      (by rwa [map_one])
    rwa [sub_add_cancel, map_one] at this
  rw [Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr hκ')] at e1
  rw [mulIdentity_19]
  exact (normIffAlgebraMap hw.1 hw.2.1 κ δ).2 (by rw [← e1]; exact h2)

theorem algebraMapInProof_119 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a))
    {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1) (x : F) (hx : PadicAlgClMaxCondition z c v r1 r2 x)
    {β : PadicAlgCl p} (hβ : subalgebraInProof c β) (hAddBound_15 : r1 ≤ ‖β‖) (hBBound_7 : ‖β‖ ≤ r2) (hOneStrictBound_6 : u β x < 1) :
    PadicAlgClMaxCondition z c v r1 r2 (x / (z - algebraMap _ F β)) := by
  intro ε hε
  have hzt : ∀ t : PadicAlgCl p, z - algebraMap _ F t ≠ 0 := fun t h =>
    hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  have hz : z ≠ 0 := by
    have := hzt 0
    rwa [map_zero, sub_zero] at this
  rcases le_or_gt r2 0 with hr2Impl | hr2Impl
  · refine ⟨0, 0, fun _ => rfl, fun a ρ hA _ hmax => ?_⟩
    exfalso
    have := norm_pos_iff.mpr hA.2.1
    linarith [le_max_right ‖a‖ ‖ρ‖]
  have hMulBound_34 : ∀ m : ℕ, (r1 = 0 → m = 0) → β ≠ 0 ∨ m = 0 := by
    intro m hm
    by_cases hb : β = 0
    · right
      apply hm
      rw [hb, norm_zero] at hAddBound_15
      linarith
    · exact Or.inl hb
  obtain ⟨μ, hμ, finsuppWeight_36⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ σ : PadicAlgCl p, ‖σ‖ < μ →
      r1 ≤ max ‖β‖ ‖σ‖ ∧ max ‖β‖ ‖σ‖ ≤ r2 := by
    by_cases hb : β = 0
    · refine ⟨r2, hr2Impl, fun σ hσ => ?_⟩
      rw [hb, norm_zero] at hAddBound_15 ⊢
      rw [max_eq_right (norm_nonneg _)]
      exact ⟨by linarith [norm_nonneg σ], hσ.le⟩
    · refine ⟨‖β‖, norm_pos_iff.mpr hb, fun σ hσ => ?_⟩
      rw [max_eq_left hσ.le]
      exact ⟨hAddBound_15, hBBound_7⟩
  have hres : ∀ (L : (PadicAlgCl p)[X]) (m : ℕ) (δ : PadicAlgCl p), (r1 = 0 → m = 0) →
      (∀ a ρ, IntegralIdentityLogCondition c a ρ → r1 ≤ max ‖a‖ ‖ρ‖ → max ‖a‖ ‖ρ‖ ≤ r2 →
        v a ρ (x - aeval z L / z ^ m) ≤ v a ρ (algebraMap _ F δ)) →
      ‖L.eval β / β ^ m‖ ≤ ‖δ‖ := fun L m δ hm hL =>
    evalLeNorm_2 hE hvImpl hu hβ x hOneStrictBound_6 L m (hMulBound_34 m hm) δ hμ
      (fun σ hA hσ => hL β σ hA (finsuppWeight_36 σ hσ).1 (finsuppWeight_36 σ hσ).2)
  obtain ⟨β', hValueNeZero_48, hMaxLtIdentity_2, encardEuclideanGeometry⟩ : ∃ β' : PadicAlgCl p, β' ≠ 0 ∧ ‖β'‖ < 1 ∧
      ∀ (L : (PadicAlgCl p)[X]) (m : ℕ), (r1 = 0 → m = 0) → ∀ a ρ, IntegralIdentityLogCondition c a ρ →
        r1 ≤ max ‖a‖ ‖ρ‖ → max ‖a‖ ‖ρ‖ ≤ r2 → ∃ s, IntegralIdentityLogCondition c 0 s ∧ r1 ≤ ‖s‖ ∧ ‖s‖ ≤ r2 ∧
          v 0 s (algebraMap _ F β') ≤ v 0 s (z - algebraMap _ F β) ∧
          v a ρ (aeval z L / z ^ m) ≤ v 0 s (aeval z L / z ^ m) := by
    by_cases hb : β = 0
    · have hCoeffIdentity_12 : r1 = 0 := by
        rw [hb, norm_zero] at hAddBound_15
        linarith
      obtain ⟨s0, hs0, hPadicAlgCl_43⟩ := NormedField.exists_norm_lt (PadicAlgCl p) hr2Impl
      have hS0NeNormPosIff : s0 ≠ 0 := norm_pos_iff.mp hs0
      have hA0Impl : IntegralIdentityLogCondition c 0 s0 := by
        refine ⟨Or.inr rfl, hS0NeNormPosIff, by linarith, ?_⟩
        rw [norm_zero, max_eq_right (norm_nonneg _)]
        rcases hc with hc | hc
        · rw [hc, norm_zero]
          exact hs0
        · exfalso
          rw [hCoeffIdentity_12] at hc
          exact (not_lt.mpr (norm_nonneg c)) hc
      refine ⟨s0, hS0NeNormPosIff, by linarith, fun L m hm a ρ hA h1Impl h2' => ?_⟩
      obtain ⟨s, hs, hsn, hle⟩ := normEqMax_5 hE hvImpl L m h2 hA h2'
      rcases le_or_gt ‖s0‖ ‖s‖ with hss | hss
      · refine ⟨s, hs, by rw [hsn]; exact h1Impl, by rw [hsn]; exact h2', ?_, hle⟩
        have hw := hvImpl 0 s hs
        exact ((normIffAlgebraMap hw.1 hw.2.1 s0 s).1 hss).trans
          (algebraMapBound_35 hw hs.2.1 β).1
      · refine ⟨s0, hA0Impl, by rw [hCoeffIdentity_12]; exact norm_nonneg _, hPadicAlgCl_43.le,
          (algebraMapBound_35 (hvImpl 0 s0 hA0Impl) hS0NeNormPosIff β).1, ?_⟩
        exact hle.trans (aevalBound_11 hE hvImpl L m hs hA0Impl hss.le (Or.inl (hm hCoeffIdentity_12)))
    · refine ⟨β, hb, hβ.1, fun L m hm a ρ hA h1Impl h2' => ?_⟩
      obtain ⟨s, hs, hsn, hle⟩ := normEqMax_5 hE hvImpl L m h2 hA h2'
      refine ⟨s, hs, by rw [hsn]; exact h1Impl, by rw [hsn]; exact h2', ?_, hle⟩
      have := (algebraMapBound_35 (hvImpl 0 s hs) hs.2.1 β).2
      rwa [zero_sub, map_neg, Valuation.map_neg] at this
  have hValueNonneg : ε * β' ≠ 0 := mul_ne_zero hε hValueNeZero_48
  obtain ⟨L, m, hm, hL⟩ := hx (ε * β') hValueNonneg
  obtain ⟨M, t0, ht0Impl, hM⟩ := padicAlgClEqEval hz β L m (hMulBound_34 m hm)
  refine ⟨M, m, hm, fun a ρ hA h1Impl h2' => ?_⟩
  have hw := hvImpl a ρ hA
  have kInProof := hA.2.1
  have hValueNonneg_5 : ε * β' * ρ ≠ 0 := mul_ne_zero hValueNonneg kInProof
  obtain ⟨L', m', hm', hL'⟩ := hx (ε * β' * ρ) hValueNonneg_5
  obtain ⟨M', hZeroLtOneDistinct, hSubtypeDistinct_3, hM'⟩ := padicAlgClEqEval hz β L' m' (hMulBound_34 m' hm')
  have ht : ‖t0‖ ≤ ‖ε * β'‖ := by
    rw [ht0Impl]
    exact hres L m _ hm hL
  have ht' : ‖hZeroLtOneDistinct‖ ≤ ‖ε * β' * ρ‖ := by
    rw [hSubtypeDistinct_3]
    exact hres L' m' _ hm' hL'
  have hMinLeRightIdentity_4 : ‖ε * β' * ρ‖ ≤ ‖ε * β'‖ := by
    rw [norm_mul (ε * β') ρ]
    exact mul_le_of_le_one_right (norm_nonneg _) hA.2.2.1.le
  have hNormEqBy_50 : ‖ε * β' * ρ‖ ≤ ‖ε * ρ‖ := by
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖ε‖ * ‖β'‖ * ‖ρ‖ = (‖ε‖ * ‖ρ‖) * ‖β'‖ := by ring
      _ ≤ (‖ε‖ * ‖ρ‖) * 1 := mul_le_mul_of_nonneg_left hMaxLtIdentity_2.le (by positivity)
      _ = ‖ε‖ * ‖ρ‖ := mul_one _
  have hNeInProof := (Valuation.ne_zero_iff (v a ρ)).mpr (hzt β)
  have subringLeCard : v a ρ (x / (z - algebraMap _ F β) - aeval z M' / z ^ m') ≤
      v a ρ (algebraMap _ F ε) := by
    have e : x / (z - algebraMap _ F β) - aeval z M' / z ^ m' =
        (x - aeval z L' / z ^ m' + algebraMap _ F hZeroLtOneDistinct) / (z - algebraMap _ F β) := by
      rw [eq_div_iff (hzt β), sub_mul, div_mul_cancel₀ _ (hzt β), mul_comm _ (z - _), hM']
      ring
    rw [e, Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr hNeInProof)]
    have hnum : v a ρ (x - aeval z L' / z ^ m' + algebraMap _ F hZeroLtOneDistinct) ≤
        v a ρ (algebraMap _ F (ε * β' * ρ)) :=
      ((v a ρ).map_add _ _).trans (max_le (hL' a ρ hA h1Impl h2')
        ((normIffAlgebraMap hw.1 hw.2.1 _ _).1 ht'))
    refine hnum.trans ?_
    calc v a ρ (algebraMap _ F (ε * β' * ρ)) ≤ v a ρ (algebraMap _ F (ε * ρ)) :=
          (normIffAlgebraMap hw.1 hw.2.1 _ _).1 hNormEqBy_50
      _ = v a ρ (algebraMap _ F ε) * v a ρ (algebraMap _ F ρ) := by rw [map_mul, map_mul]
      _ ≤ v a ρ (algebraMap _ F ε) * v a ρ (z - algebraMap _ F β) :=
          mul_le_mul' le_rfl (algebraMapBound_35 hw kInProof β).1
  have lieSubalgebraLeCard : v a ρ (aeval z M' / z ^ m' - aeval z M / z ^ m) ≤ v a ρ (algebraMap _ F ε) := by
    have eq : aeval z M' / z ^ m' - aeval z M / z ^ m =
        aeval z (M' * X ^ m - M * X ^ m') / z ^ (m' + m) := by
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, pow_add]
      field_simp
    have hmm : r1 = 0 → m' + m = 0 := fun h => by rw [hm' h, hm h]
    obtain ⟨s, hs, hs1, hs2Impl, hSDistinct, hle⟩ := encardEuclideanGeometry _ _ hmm a ρ hA h1Impl h2'
    rw [← eq] at hle
    refine hle.trans ?_
    have hws := hvImpl 0 s hs
    have hPowStrictBound_2 : v 0 s (algebraMap _ F ε) = v a ρ (algebraMap _ F ε) :=
      leAntisymmH0Eq ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hε))
        ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hε)) (hws.1 _) (hw.1 _)
        (by rw [hws.2.1, hw.2.1])
    rw [← hPowStrictBound_2]
    have hmax : max ‖(0 : PadicAlgCl p)‖ ‖s‖ = ‖s‖ := by
      rw [norm_zero, max_eq_right (norm_nonneg _)]
    have hA1 := hL 0 s hs (by rw [hmax]; exact hs1) (by rw [hmax]; exact hs2Impl)
    have hA2 := hL' 0 s hs (by rw [hmax]; exact hs1) (by rw [hmax]; exact hs2Impl)
    have e : aeval z M' / z ^ m' - aeval z M / z ^ m = ((aeval z L' / z ^ m' - x) +
        (x - aeval z L / z ^ m) + algebraMap _ F (t0 - hZeroLtOneDistinct)) / (z - algebraMap _ F β) := by
      rw [eq_div_iff (hzt β), sub_mul, mul_comm (aeval z M' / z ^ m'),
        mul_comm (aeval z M / z ^ m), hM', hM, map_sub]
      ring
    have hns := (Valuation.ne_zero_iff (v 0 s)).mpr (hzt β)
    rw [e, Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr hns)]
    have hc0 := normIffAlgebraMap hws.1 hws.2.1
    have hnum : v 0 s ((aeval z L' / z ^ m' - x) + (x - aeval z L / z ^ m) +
        algebraMap _ F (t0 - hZeroLtOneDistinct)) ≤ v 0 s (algebraMap _ F (ε * β')) := by
      refine ((v 0 s).map_add _ _).trans (max_le (((v 0 s).map_add _ _).trans (max_le ?_ hA1)) ?_)
      · rw [Valuation.map_sub_swap]
        exact hA2.trans ((hc0 _ _).1 hMinLeRightIdentity_4)
      · rw [map_sub]
        exact (v 0 s).map_sub_le ((hc0 _ _).1 ht) ((hc0 _ _).1 (ht'.trans hMinLeRightIdentity_4))
    refine hnum.trans ?_
    rw [map_mul, map_mul]
    exact mul_le_mul' le_rfl hSDistinct
  have e : x / (z - algebraMap _ F β) - aeval z M / z ^ m =
      (x / (z - algebraMap _ F β) - aeval z M' / z ^ m') +
        (aeval z M' / z ^ m' - aeval z M / z ^ m) := by ring
  rw [e]
  exact ((v a ρ).map_add _ _).trans (max_le subringLeCard lieSubalgebraLeCard)

theorem algebraMapLeOne_22 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u)
    (t : PadicAlgCl p) : u (algebraMap _ F t) ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht]
  · refine le_of_eq (oneIdentity_341 ?_ (hu.1 _) (hu.2 t))
    exact (Valuation.ne_zero_iff u).2 ((map_ne_zero (algebraMap (PadicAlgCl p) F)).2 ht)

theorem algebraMapLtOne_34 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {b : PadicAlgCl p} {u : Valuation F Γ}
    (hu : PlacePadicAlgClCondition z η b u) : u (z - algebraMap _ F b) < 1 := by
  have h0 : u (z - algebraMap _ F b) ≠ 0 := by
    intro h
    have h1 := hu.2.1
    rw [h] at h1
    simp [primrecSucc] at h1
  exact oneStrictBound_94 h0 (hu.1.1 _) (by rw [hu.2.1]; norm_num)

theorem algebraMapLeOne_21 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {b : PadicAlgCl p} {u : Valuation F Γ}
    (hu : PlacePadicAlgClCondition z η b u) (γ : PadicAlgCl p) : u (z - algebraMap _ F γ) ≤ 1 := by
  have he : z - algebraMap _ F γ = (z - algebraMap _ F b) + algebraMap _ F (b - γ) := by
    rw [map_sub]; ring
  rw [he]
  exact Valuation.map_add_le u (algebraMapLtOne_34 hu).le (algebraMapLeOne_22 hu.1 _)

theorem algebraMapBound_40 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {u : PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a))
    {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1)
    (S : Multiset (PadicAlgCl p)) (hS : ∀ γ ∈ S, r1 ≤ ‖γ‖ ∧ ‖γ‖ ≤ r2) :
    ∀ x : F, (∀ b, subalgebraInProof c b → r1 ≤ ‖b‖ → ‖b‖ ≤ r2 → u b x ≤ 1) →
      PadicAlgClMaxCondition z c v r1 r2 (x * (S.map fun γ => z - algebraMap _ F γ).prod) →
      PadicAlgClMaxCondition z c v r1 r2 x := by
  induction S using Multiset.induction_on with
  | empty => intro x _ h; simpa using h
  | cons β S ih =>
    intro x hx h
    have hβ := hS β (Multiset.mem_cons_self β S)
    have hb : subalgebraInProof c β := ⟨lt_of_le_of_lt hβ.2 h2, hc.imp id fun h => lt_of_lt_of_le h hβ.1⟩
    have hNeInProof : z - algebraMap _ F β ≠ 0 := by
      intro h0
      rw [sub_eq_zero] at h0
      exact hE.free (by rw [h0]; exact isAlgebraic_algebraMap β)
    have hy : PadicAlgClMaxCondition z c v r1 r2 (x * (z - algebraMap _ F β)) := by
      refine ih (fun γ hγ => hS γ (Multiset.mem_cons_of_mem hγ)) _ ?_ ?_
      · intro b hb' hb1 hb2
        rw [map_mul]
        exact mul_le_one' (hx b hb' hb1 hb2) (algebraMapLeOne_21 (hu b hb') β)
      · simpa [Multiset.map_cons, Multiset.prod_cons, mul_assoc, mul_comm, mul_left_comm] using h
    rw [← mul_div_cancel_right₀ x hNeInProof]
    refine algebraMapInProof_119 hE hvImpl hu h1 h12 h2 hc _ hy hb hβ.1 hβ.2 ?_
    rw [map_mul]
    calc u β x * u β (z - algebraMap _ F β) ≤ u β (z - algebraMap _ F β) := by
          rw [mul_comm]; exact mul_le_one' le_rfl (hx β hb hβ.1 hβ.2)
      _ < 1 := algebraMapLtOne_34 (hu β hb)


theorem padicAlgClAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a))
    {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1) (x : F) (hx : ∀ b, subalgebraInProof c b → r1 ≤ ‖b‖ → ‖b‖ ≤ r2 → u b x ≤ 1) :
    PadicAlgClMaxCondition z c v r1 r2 x := by
  obtain ⟨hC, -, -, hG, -, hMul⟩ := padicAlgClAlgebraMap_2 hE hvImpl h1 h12 h2 hc
  obtain ⟨A, Q, hQ, hPadicAlgCl_37⟩ := padicAlgClNeMvPolynomial hE x
  have hA := mvPolynomialAeval_52 hE hvImpl h1 h12 h2 hc A
  classical
  set f : PadicAlgCl p → F := fun γ => z - algebraMap _ F γ with hf
  set W := Q.roots.filter (fun γ => r1 ≤ ‖γ‖ ∧ ‖γ‖ ≤ r2) with hW
  set O := Q.roots.filter (fun γ => ¬ (r1 ≤ ‖γ‖ ∧ ‖γ‖ ≤ r2)) with hO
  have hsplit : (Q.roots.map f).prod = (W.map f).prod * (O.map f).prod := by
    rw [← Multiset.prod_add, ← Multiset.map_add, hW, hO, Multiset.filter_add_not]
  have hQe : aeval z Q = algebraMap _ F Q.leadingCoeff * (Q.roots.map f).prod := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := Q))]
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun γ _ => ?_
    simp [f]
  have hQz : aeval z Q ≠ 0 := fun h => hE.free ⟨Q, hQ, h⟩
  rw [hQe, hsplit] at hQz
  have hl : algebraMap _ F Q.leadingCoeff ≠ 0 := left_ne_zero_of_mul hQz
  have hWO : (W.map f).prod * (O.map f).prod ≠ 0 := right_ne_zero_of_mul hQz
  have hWne : (W.map f).prod ≠ 0 := left_ne_zero_of_mul hWO
  have hOne : (O.map f).prod ≠ 0 := right_ne_zero_of_mul hWO
  have hy : x * (W.map f).prod = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A *
      (algebraMap _ F Q.leadingCoeff)⁻¹ * (O.map fun γ => (f γ)⁻¹).prod := by
    rw [hPadicAlgCl_37, hQe, hsplit, Multiset.prod_map_inv]
    field_simp
  have valuationInProof_86 : PadicAlgClMaxCondition z c v r1 r2 (algebraMap _ F Q.leadingCoeff)⁻¹ := by
    simpa [map_inv₀] using hC Q.leadingCoeff⁻¹
  have hProdEqBy_2 : PadicAlgClMaxCondition z c v r1 r2 (O.map fun γ => (f γ)⁻¹).prod := by
    refine Multiset.prod_induction _ _ (fun a b ha hb => hMul a b ha hb) ?_ ?_
    · simpa using hC 1
    · intro a ha
      obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.1 ha
      have hγ' := (Multiset.mem_filter.1 hγ).2
      have hout : ‖γ‖ < r1 ∨ r2 < ‖γ‖ := by
        rcases le_or_gt r1 ‖γ‖ with hr | hr
        · exact Or.inr (lt_of_not_ge fun hh => hγ' ⟨hr, hh⟩)
        · exact Or.inl hr
      exact hG γ hout
  have hyw : PadicAlgClMaxCondition z c v r1 r2 (x * (W.map f).prod) := by
    rw [hy]
    exact hMul _ _ (hMul _ _ hA valuationInProof_86) hProdEqBy_2
  exact algebraMapBound_40 hE hvImpl hu h1 h12 h2 hc W (fun γ hγ => (Multiset.mem_filter.1 hγ).2) x
    hx hyw

theorem iffWithZeroNeZeroIffExists_3 {γ γ' : Γ} (h0 : γ ≠ 0) (h0Impl : γ' ≠ 0) (subgroupZMod_3 : primrecSucc γ = 0)
    (hPrimrecSuccEqZero_8 : primrecSucc γ' = 0) : γ ≤ γ' ↔ logLeNatAbs γ ≤ logLeNatAbs γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0Impl
  have hLogLeLx : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by simp [logLeNatAbs]
  have hLogBound_51 : logLeNatAbs (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by simp [logLeNatAbs]
  have subringIdentity_59 : primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by simp [primrecSucc]
  have hPrimrecSuccEqZero_6 : primrecSucc (y : Γ) = -(ofLex (Multiplicative.toAdd y)).2 := by simp [primrecSucc]
  rw [subringIdentity_59, neg_eq_zero] at subgroupZMod_3
  rw [hPrimrecSuccEqZero_6, neg_eq_zero] at hPrimrecSuccEqZero_8
  rw [hLogLeLx, hLogBound_51, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [subgroupZMod_3, hPrimrecSuccEqZero_8]⟩

theorem algebraMapIffNorm {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (t t' : PadicAlgCl p) :
    w (algebraMap _ F t) ≤ w (algebraMap _ F t') ↔ ‖t‖ ≤ ‖t'‖ := by
  by_cases ht : t = 0
  · simp [ht]
  by_cases ht' : t' = 0
  · subst ht'
    simp only [map_zero, norm_zero]
    constructor
    · intro h
      exact absurd (le_antisymm h zero_le') (by simpa using ht)
    · intro h
      exact absurd (norm_le_zero_iff.mp h) ht
  rw [iffWithZeroNeZeroIffExists_3 (by simpa using ht) (by simpa using ht') (hw.1 _) (hw.1 _),
    hw.2.1, hw.2.1, Real.log_le_log_iff (norm_pos_iff.mpr ht) (norm_pos_iff.mpr ht')]

theorem algebraMapIffNorm_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (t t' : PadicAlgCl p) :
    w (algebraMap _ F t) < w (algebraMap _ F t') ↔ ‖t‖ < ‖t'‖ := by
  rw [← not_le, ← not_le, algebraMapIffNorm hw]

theorem aevalEqSupport_16 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η 0 s w) (hs : s ≠ 0) (P : (PadicAlgCl p)[X]) :
    w (aeval z P) = (P.comp (C s * X)).support.sup
      fun n => w (algebraMap _ F (P.coeff n * s ^ n)) := by
  have hs' : algebraMap (PadicAlgCl p) F s ≠ 0 := by simpa using hs
  have hq : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap _ F s) (C s * X) = z := by
    simp only [map_zero, sub_zero, map_mul, aeval_C, aeval_X]
    field_simp
  have hz : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap _ F s) (P.comp (C s * X)) =
      aeval z P := by
    rw [aeval_comp, hq]
  rw [← hz, hw.2.2.1]
  simp only [comp_C_mul_X_coeff]

theorem aevalIffCoeff_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η 0 s w) (hs : s ≠ 0) (P : (PadicAlgCl p)[X]) (t : PadicAlgCl p) :
    w (aeval z P) ≤ w (algebraMap _ F t) ↔ ∀ n, ‖P.coeff n‖ * ‖s‖ ^ n ≤ ‖t‖ := by
  rw [aevalEqSupport_16 hw hs, Finset.sup_le_iff]
  constructor
  · intro h n
    by_cases hn : n ∈ (P.comp (C s * X)).support
    · have := (algebraMapIffNorm hw _ _).mp (h n hn)
      rwa [norm_mul, norm_pow] at this
    · rw [Polynomial.mem_support_iff, not_not, comp_C_mul_X_coeff] at hn
      rw [← norm_pow, ← norm_mul, hn, norm_zero]
      exact norm_nonneg _
  · intro h n _
    rw [algebraMapIffNorm hw, norm_mul, norm_pow]
    exact h n

theorem aevalIffCoeff_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η 0 s w) (hs : s ≠ 0) (P : (PadicAlgCl p)[X]) {t : PadicAlgCl p}
    (ht : t ≠ 0) :
    w (aeval z P) < w (algebraMap _ F t) ↔ ∀ n, ‖P.coeff n‖ * ‖s‖ ^ n < ‖t‖ := by
  have hbot : (⊥ : Γ) < w (algebraMap _ F t) := by
    rw [bot_lt_iff_ne_bot]
    intro h
    have h' : w (algebraMap _ F t) = 0 := h
    simp [ht] at h'
  rw [aevalEqSupport_16 hw hs, Finset.sup_lt_iff hbot]
  constructor
  · intro h n
    by_cases hn : n ∈ (P.comp (C s * X)).support
    · have := (algebraMapIffNorm_4 hw _ _).mp (h n hn)
      rwa [norm_mul, norm_pow] at this
    · rw [Polynomial.mem_support_iff, not_not, comp_C_mul_X_coeff] at hn
      rw [← norm_pow, ← norm_mul, hn, norm_zero]
      exact norm_pos_iff.mpr ht
  · intro h n _
    rw [algebraMapIffNorm_4 hw, norm_mul, norm_pow]
    exact h n

theorem algebraMapIdentity_473 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η 0 s w) (hs : s ≠ 0) : w z = w (algebraMap _ F s) := by
  have h := aevalEqSupport_16 hw hs X
  rw [aeval_X, X_comp, support_C_mul_X hs, Finset.sup_singleton, coeff_X_one, one_mul,
    pow_one] at h
  exact h

theorem iffMapDivDivLtOne {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hy : y ≠ 0) : w (x / y) < 1 ↔ w x < w y := by
  have hwy : w y ≠ 0 := by simpa using hy
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr hwy)]

theorem i0Bound {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∃ i0 i1Impl : ℕ, (∀ a, ‖P.coeff a‖ ≤ A) ∧ ‖P.coeff i0‖ = A ∧
      ‖P.coeff i1Impl‖ = A ∧ ∀ a, ‖P.coeff a‖ = A → i0 ≤ a ∧ a ≤ i1Impl := by
  obtain ⟨a0, ha0, hmax⟩ :=
    P.support.exists_max_image (fun a => ‖P.coeff a‖) (support_nonempty.mpr hP)
  have hA : 0 < ‖P.coeff a0‖ := norm_pos_iff.mpr (Polynomial.mem_support_iff.mp ha0)
  have hle : ∀ a, ‖P.coeff a‖ ≤ ‖P.coeff a0‖ := by
    intro a
    by_cases ha : a ∈ P.support
    · exact hmax a ha
    · rw [Polynomial.notMem_support_iff.mp ha, norm_zero]
      exact hA.le
  set S := P.support.filter (fun a => ‖P.coeff a‖ = ‖P.coeff a0‖) with hSdef
  have hS : S.Nonempty := ⟨a0, Finset.mem_filter.mpr ⟨ha0, rfl⟩⟩
  refine ⟨‖P.coeff a0‖, hA, S.min' hS, S.max' hS, hle, (Finset.mem_filter.mp (S.min'_mem hS)).2,
    (Finset.mem_filter.mp (S.max'_mem hS)).2, fun a ha => ?_⟩
  have haS : a ∈ S := by
    refine Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr fun h0 => ?_, ha⟩
    rw [h0, norm_zero] at ha
    linarith
  exact ⟨S.min'_le a haS, S.le_max' a haS⟩

theorem coeffEqMul_6 {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) {A B : ℝ}
    (hAB : 0 < A * B) {i j : ℕ} (hPi : ‖P.coeff i‖ = A) (hQj : ‖Q.coeff j‖ = B)
    (hlt : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal (i + j), x ≠ (i, j) →
      ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ < A * B) :
    ‖(P * Q).coeff (i + j)‖ = A * B := by
  have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
  have hOneBound_24 : ‖P.coeff i * Q.coeff j‖ = A * B := by rw [norm_mul, hPi, hQj]
  have hrestImpl : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j),
      P.coeff x.1 * Q.coeff x.2‖ < A * B := by
    rcases ((Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j)).eq_empty_or_nonempty
      with h | h
    · rw [h, Finset.sum_empty, norm_zero]
      exact hAB
    · obtain ⟨x, hx, hx'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h
        (fun x => P.coeff x.1 * Q.coeff x.2)
      obtain ⟨hNeInProof, hxm⟩ := Finset.mem_erase.mp hx
      refine hx'.trans_lt ?_
      rw [norm_mul]
      exact hlt x hxm hNeInProof
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hOneBound_24]; exact hrestImpl.ne'),
    hOneBound_24, max_eq_left hrestImpl.le]

theorem coeffLeMul_19 {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) {A B : ℝ}
    (hA : 0 ≤ A) (hP : ∀ a, ‖P.coeff a‖ ≤ A) (hQ : ∀ b, ‖Q.coeff b‖ ≤ B) (N : ℕ) :
    ‖(P * Q).coeff N‖ ≤ A * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hQ 0)
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hA hB) fun x _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hP _) (hQ _) (norm_nonneg _) hA

theorem coeffStrictBound_4 {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) (hP : P ≠ 0)
    (hQ : Q ≠ 0) (e : ℕ) (he : ∀ N, N ≠ e → ‖(P * Q).coeff N‖ < ‖(P * Q).coeff e‖) :
    ∃ d, ∀ k, k ≠ d → ‖P.coeff k‖ < ‖P.coeff d‖ := by
  obtain ⟨A, hA, i0, i1Impl, hPle, hi0Impl, hi1, hI0Bound⟩ := i0Bound P hP
  obtain ⟨B, hB, j0Impl, j1Impl, hleInProof, hj0, hj1, hI0Bound_2⟩ := i0Bound Q hQ
  have hAB := mul_pos hA hB
  have hbound := coeffLeMul_19 P Q hA.le hPle hleInProof
  have hToRealEqBy_2 : ∀ a, (a < i0 ∨ i1Impl < a) → ‖P.coeff a‖ < A := fun a ha =>
    lt_of_le_of_ne (hPle a) fun h' => by have := hI0Bound a h'; omega
  have hMaxIdentity_9 : ∀ b, (b < j0Impl ∨ j1Impl < b) → ‖Q.coeff b‖ < B := fun b hb =>
    lt_of_le_of_ne (hleInProof b) fun h' => by have := hI0Bound_2 b h'; omega
  have hCoeffIdentity_87 : ∀ a b, ‖P.coeff a‖ < A → ‖P.coeff a‖ * ‖Q.coeff b‖ < A * B := fun a b h =>
    calc ‖P.coeff a‖ * ‖Q.coeff b‖ ≤ ‖P.coeff a‖ * B :=
          mul_le_mul_of_nonneg_left (hleInProof b) (norm_nonneg _)
      _ < A * B := mul_lt_mul_of_pos_right h hB
  have hCoeffIdentity_72 : ∀ a b, ‖Q.coeff b‖ < B → ‖P.coeff a‖ * ‖Q.coeff b‖ < A * B := fun a b h =>
    calc ‖P.coeff a‖ * ‖Q.coeff b‖ ≤ A * ‖Q.coeff b‖ :=
          mul_le_mul_of_nonneg_right (hPle a) (norm_nonneg _)
      _ < A * B := mul_lt_mul_of_pos_left h hA
  have hlowImpl : ‖(P * Q).coeff (i0 + j0Impl)‖ = A * B := by
    refine coeffEqMul_6 P Q hAB hi0Impl hj0 fun x hx hNeInProof => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases lt_trichotomy x.1 i0 with h | h | h
    · exact hCoeffIdentity_87 _ _ (hToRealEqBy_2 _ (Or.inl h))
    · exact absurd (Prod.ext h (by dsimp only; omega)) hNeInProof
    · exact hCoeffIdentity_72 _ _ (hMaxIdentity_9 _ (Or.inl (by omega)))
  have hAddBound_17 : ‖(P * Q).coeff (i1Impl + j1Impl)‖ = A * B := by
    refine coeffEqMul_6 P Q hAB hi1 hj1 fun x hx hNeInProof => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases lt_trichotomy x.1 i1Impl with h | h | h
    · exact hCoeffIdentity_72 _ _ (hMaxIdentity_9 _ (Or.inr (by omega)))
    · exact absurd (Prod.ext h (by dsimp only; omega)) hNeInProof
    · exact hCoeffIdentity_87 _ _ (hToRealEqBy_2 _ (Or.inr h))
  have e1 : i0 + j0Impl = e := by
    by_contra hNeInProof
    have := he _ hNeInProof
    rw [hlowImpl] at this
    linarith [hbound e]
  have e2 : i1Impl + j1Impl = e := by
    by_contra hNeInProof
    have := he _ hNeInProof
    rw [hAddBound_17] at this
    linarith [hbound e]
  have hii : i0 ≤ i1Impl := (hI0Bound _ hi0Impl).2
  have hjj : j0Impl ≤ j1Impl := (hI0Bound_2 _ hj0).2
  refine ⟨i0, fun k hk => ?_⟩
  rw [hi0Impl]
  refine lt_of_le_of_ne (hPle k) fun h' => hk ?_
  have := hI0Bound k h'
  omega

theorem coeffStrictBound_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} (hz : z ≠ 0) {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η 0 s w) (hs : s ≠ 0) (L M : (PadicAlgCl p)[X]) (m n : ℕ)
    (h : w (aeval z L / z ^ m * (aeval z M / z ^ n) - 1) < 1) :
    ∃ d, ∀ k, k ≠ d → ‖L.coeff k‖ * ‖s‖ ^ k < ‖L.coeff d‖ * ‖s‖ ^ d := by
  have hSubringMemDep : z ^ (m + n) ≠ 0 := pow_ne_zero _ hz
  have heq : aeval z L / z ^ m * (aeval z M / z ^ n) - 1 =
      aeval z (L * M - X ^ (m + n)) / z ^ (m + n) := by
    simp only [map_sub, map_mul, map_pow, aeval_X]
    field_simp
    ring
  rw [heq, iffMapDivDivLtOne w hSubringMemDep, map_pow, algebraMapIdentity_473 hw hs,
    show w (algebraMap _ F s) ^ (m + n) = w (algebraMap _ F (s ^ (m + n))) by
      rw [map_pow, map_pow],
    aevalIffCoeff_2 hw hs _ (pow_ne_zero _ hs)] at h
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hE : ∀ N, ‖(L * M).coeff N - if N = m + n then 1 else 0‖ * ‖s‖ ^ N < ‖s‖ ^ (m + n) := by
    intro N
    have := h N
    rwa [coeff_sub, coeff_X_pow, norm_pow] at this
  have hdiag : ‖(L * M).coeff (m + n)‖ = 1 := by
    have h1 := hE (m + n)
    rw [if_pos rfl] at h1
    have h2 : ‖(L * M).coeff (m + n) - 1‖ < 1 := by
      have hp : 0 < ‖s‖ ^ (m + n) := pow_pos hs0 _
      nlinarith
    have h3 : (L * M).coeff (m + n) = 1 + ((L * M).coeff (m + n) - 1) := by ring
    rw [h3, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h2.ne'),
      norm_one, max_eq_left h2.le]
  have hL : L ≠ 0 := by
    rintro rfl
    simp at hdiag
  have hM : M ≠ 0 := by
    rintro rfl
    simp at hdiag
  have hsn : s ∈ nonZeroDivisors (PadicAlgCl p) := mem_nonZeroDivisors_of_ne_zero hs
  have hPQ : L.comp (C s * X) * M.comp (C s * X) = (L * M).comp (C s * X) :=
    (Polynomial.mul_comp L M _).symm
  obtain ⟨d, hd⟩ := coeffStrictBound_4 (L.comp (C s * X)) (M.comp (C s * X))
    (by rwa [Ne, comp_C_mul_X_eq_zero_iff hsn]) (by rwa [Ne, comp_C_mul_X_eq_zero_iff hsn])
    (m + n) (by
      intro N hN
      rw [hPQ, comp_C_mul_X_coeff, comp_C_mul_X_coeff, norm_mul, norm_mul, norm_pow, norm_pow,
        hdiag, one_mul]
      have := hE N
      rwa [if_neg hN, sub_zero] at this)
  refine ⟨d, fun k hk => ?_⟩
  have := hd k hk
  rwa [comp_C_mul_X_coeff, comp_C_mul_X_coeff, norm_mul, norm_mul, norm_pow, norm_pow] at this

theorem normNeCoeff {p : ℕ} [Fact p.Prime] (L : (PadicAlgCl p)[X])
    {s s' : PadicAlgCl p} (hs0 : 0 < ‖s‖) (hss : ‖s‖ < ‖s'‖) {i j : ℕ} (hij : i ≠ j)
    (hi : ∀ k, k ≠ i → ‖L.coeff k‖ * ‖s‖ ^ k < ‖L.coeff i‖ * ‖s‖ ^ i)
    (hj : ∀ k, k ≠ j → ‖L.coeff k‖ * ‖s'‖ ^ k < ‖L.coeff j‖ * ‖s'‖ ^ j) :
    ∃ τ : PadicAlgCl p, ‖s‖ < ‖τ‖ ∧ ‖τ‖ < ‖s'‖ ∧ ∃ k, k ≠ i ∧
      ‖L.coeff k‖ * ‖τ‖ ^ k = ‖L.coeff i‖ * ‖τ‖ ^ i ∧
      ∀ k', ‖L.coeff k'‖ * ‖τ‖ ^ k' ≤ ‖L.coeff i‖ * ‖τ‖ ^ i := by
  have hFinitePlaceIdentity_2 : 0 < ‖s'‖ := hs0.trans hss
  have isIntegralInProof_182 : 0 < ‖L.coeff i‖ := by
    have h1 := hi j hij.symm
    have h2 : 0 ≤ ‖L.coeff j‖ * ‖s‖ ^ j := by positivity
    rcases (norm_nonneg (L.coeff i)).eq_or_lt with h | h
    · rw [← h, zero_mul] at h1
      linarith
    · exact h
  have hBInProof_3 : 0 < ‖L.coeff j‖ := by
    have h1 := hj i hij
    have h2 : 0 ≤ ‖L.coeff i‖ * ‖s'‖ ^ i := by positivity
    rcases (norm_nonneg (L.coeff j)).eq_or_lt with h | h
    · rw [← h, zero_mul] at h1
      linarith
    · exact h
  have hij' : i < j := by
    by_contra hle
    push_neg at hle
    obtain ⟨d, hd⟩ : ∃ d, i = j + d := ⟨i - j, by omega⟩
    have h1 := hi j hij.symm
    have h2 := hj i hij
    rw [hd, pow_add] at h1 h2
    have hpos : 0 < ‖s‖ ^ j := pow_pos hs0 j
    have h1Impl : ‖L.coeff j‖ < ‖L.coeff i‖ * ‖s‖ ^ d := by
      rw [hd]
      refine lt_of_mul_lt_mul_right (a := ‖s‖ ^ j) ?_ hpos.le
      linarith
    have h3 : ‖L.coeff j‖ < ‖L.coeff i‖ * ‖s'‖ ^ d :=
      h1Impl.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hss.le d)
        (norm_nonneg _))
    have h4 := mul_lt_mul_of_pos_right h3 (pow_pos hFinitePlaceIdentity_2 j)
    rw [hd] at h4
    linarith
  have oneLeExpExp : ∀ k, ∃ τ : PadicAlgCl p, i < k → τ ^ (k - i) = L.coeff i / L.coeff k := by
    intro k
    by_cases hk : i < k
    · obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (L.coeff i / L.coeff k)
        (by omega : 0 < k - i)
      exact ⟨τ, fun _ => hτ⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose mvPowerSeriesFac hCardIdentity_10 using oneLeExpExp
  set S := L.support.filter (fun k => i < k) with hSdef
  have hjSImpl : j ∈ S :=
    Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr (norm_pos_iff.mp hBInProof_3), hij'⟩
  obtain ⟨mvPolynomialInProof, hMvPolynomialExistsMaxImage, hMvPolynomial_34⟩ := S.exists_min_image (fun k => ‖mvPowerSeriesFac k‖) ⟨j, hjSImpl⟩
  have hnorm : ∀ k ∈ S, ‖L.coeff k‖ * ‖mvPowerSeriesFac k‖ ^ (k - i) = ‖L.coeff i‖ := by
    intro k hk
    obtain ⟨mulIdentity_8, hik⟩ := Finset.mem_filter.mp hk
    have hPowBound_81 : ‖L.coeff k‖ ≠ 0 := norm_ne_zero_iff.mpr (Polynomial.mem_support_iff.mp mulIdentity_8)
    rw [← norm_pow, hCardIdentity_10 k hik, norm_div]
    field_simp
  have hsplit : ∀ (r : ℝ) (a b : ℕ), a ≤ b → r ^ b = r ^ (b - a) * r ^ a := by
    intro r a b hab
    rw [← pow_add, Nat.sub_add_cancel hab]
  obtain ⟨hMemFilter_12, hMemFilter_7⟩ := Finset.mem_filter.mp hMvPolynomialExistsMaxImage
  have hDivMulCancelIdentity : ‖s‖ < ‖mvPowerSeriesFac mvPolynomialInProof‖ := by
    have h1 := hi mvPolynomialInProof (by omega)
    rw [hsplit _ i mvPolynomialInProof hMemFilter_7.le] at h1
    have hCoeffEqNormPosIff : 0 < ‖L.coeff mvPolynomialInProof‖ := norm_pos_iff.mpr (Polynomial.mem_support_iff.mp hMemFilter_12)
    have h2 : ‖L.coeff mvPolynomialInProof‖ * ‖s‖ ^ (mvPolynomialInProof - i) < ‖L.coeff mvPolynomialInProof‖ * ‖mvPowerSeriesFac mvPolynomialInProof‖ ^ (mvPolynomialInProof - i) := by
      rw [hnorm mvPolynomialInProof hMvPolynomialExistsMaxImage]
      refine lt_of_mul_lt_mul_right (a := ‖s‖ ^ i) ?_ (pow_pos hs0 i).le
      linarith
    exact lt_of_pow_lt_pow_left₀ (mvPolynomialInProof - i) (norm_nonneg _) (lt_of_mul_lt_mul_left h2 hCoeffEqNormPosIff.le)
  have hMvPolynomialEqBy_29 : ‖mvPowerSeriesFac mvPolynomialInProof‖ < ‖s'‖ := by
    refine (hMvPolynomial_34 j hjSImpl).trans_lt ?_
    have h1 := hj i hij
    rw [hsplit _ i j hij'.le] at h1
    have h2 : ‖L.coeff j‖ * ‖mvPowerSeriesFac j‖ ^ (j - i) < ‖L.coeff j‖ * ‖s'‖ ^ (j - i) := by
      rw [hnorm j hjSImpl]
      refine lt_of_mul_lt_mul_right (a := ‖s'‖ ^ i) ?_ (pow_pos hFinitePlaceIdentity_2 i).le
      linarith
    exact lt_of_pow_lt_pow_left₀ (j - i) (norm_nonneg _) (lt_of_mul_lt_mul_left h2 hBInProof_3.le)
  refine ⟨mvPowerSeriesFac mvPolynomialInProof, hDivMulCancelIdentity, hMvPolynomialEqBy_29, mvPolynomialInProof, by omega, ?_, fun k' => ?_⟩
  · rw [hsplit _ i mvPolynomialInProof hMemFilter_7.le, ← mul_assoc, hnorm mvPolynomialInProof hMvPolynomialExistsMaxImage]
  · rcases lt_trichotomy k' i with h | h | h
    · have h1 := hi k' (by omega)
      rw [hsplit _ k' i h.le] at h1
      have h2 : ‖L.coeff k'‖ < ‖L.coeff i‖ * ‖s‖ ^ (i - k') := by
        refine lt_of_mul_lt_mul_right (a := ‖s‖ ^ k') ?_ (pow_pos hs0 k').le
        linarith
      have h3 : ‖L.coeff k'‖ ≤ ‖L.coeff i‖ * ‖mvPowerSeriesFac mvPolynomialInProof‖ ^ (i - k') :=
        h2.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hDivMulCancelIdentity.le _)
          (norm_nonneg _))
      rw [hsplit _ k' i h.le]
      have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg (norm_nonneg (mvPowerSeriesFac mvPolynomialInProof)) k')
      linarith
    · rw [h]
    · by_cases hk' : k' ∈ L.support
      · have hMemFilterIdentity_12 : k' ∈ S := Finset.mem_filter.mpr ⟨hk', h⟩
        have h1 : ‖mvPowerSeriesFac mvPolynomialInProof‖ ^ (k' - i) ≤ ‖mvPowerSeriesFac k'‖ ^ (k' - i) :=
          pow_le_pow_left₀ (norm_nonneg _) (hMvPolynomial_34 k' hMemFilterIdentity_12) _
        have h2 : ‖L.coeff k'‖ * ‖mvPowerSeriesFac mvPolynomialInProof‖ ^ (k' - i) ≤ ‖L.coeff i‖ := by
          rw [← hnorm k' hMemFilterIdentity_12]
          exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        rw [hsplit _ i k' h.le, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (norm_nonneg _) _)
      · rw [Polynomial.notMem_support_iff.mp hk', norm_zero, zero_mul]
        positivity

theorem normLeAeval_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (L M : (PadicAlgCl p)[X]) (m n : ℕ) {r1 r2 : ℝ}
    (hlocMon : ∀ s, IntegralIdentityLogCondition c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s (aeval z L / z ^ m * (aeval z M / z ^ n) - 1) < 1) :
    ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ, ∀ s, IntegralIdentityLogCondition c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s (aeval z L / z ^ m / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
  have hz : z ≠ 0 := by
    rintro rfl
    exact hE.free isAlgebraic_zero
  have hdom : ∀ s, IntegralIdentityLogCondition c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      ∃ d, ∀ k, k ≠ d → ‖L.coeff k‖ * ‖s‖ ^ k < ‖L.coeff d‖ * ‖s‖ ^ d :=
    fun s hs h1 h2 => coeffStrictBound_2 hz (hvImpl 0 s hs) hs.2.1 L M m n (hlocMon s hs h1 h2)
  by_cases hW : ∃ s0, IntegralIdentityLogCondition c 0 s0 ∧ r1 ≤ ‖s0‖ ∧ ‖s0‖ ≤ r2
  swap
  · exact ⟨1, one_ne_zero, 0, fun s hs h1 h2 => absurd ⟨s, hs, h1, h2⟩ hW⟩
  obtain ⟨s0, hs0, h01Impl, hAddSubgroupBound⟩ := hW
  obtain ⟨d0, hd0Impl⟩ := hdom s0 hs0 h01Impl hAddSubgroupBound
  have hmax : ∀ x : PadicAlgCl p, max ‖(0 : PadicAlgCl p)‖ ‖x‖ = ‖x‖ := fun x => by
    rw [norm_zero, max_eq_right (norm_nonneg _)]
  have key : ∀ (mulBoundInProof constantCoeffEqAdd : PadicAlgCl p) (i j : ℕ), IntegralIdentityLogCondition c 0 mulBoundInProof → r1 ≤ ‖mulBoundInProof‖ → IntegralIdentityLogCondition c 0 constantCoeffEqAdd →
      ‖constantCoeffEqAdd‖ ≤ r2 → ‖mulBoundInProof‖ < ‖constantCoeffEqAdd‖ → i ≠ j →
      (∀ k, k ≠ i → ‖L.coeff k‖ * ‖mulBoundInProof‖ ^ k < ‖L.coeff i‖ * ‖mulBoundInProof‖ ^ i) →
      (∀ k, k ≠ j → ‖L.coeff k‖ * ‖constantCoeffEqAdd‖ ^ k < ‖L.coeff j‖ * ‖constantCoeffEqAdd‖ ^ j) → False := by
    intro mulBoundInProof constantCoeffEqAdd i j ha ha1Impl hb hb2 hab hij hi hj
    have hMulBoundEqNormPosIff : 0 < ‖mulBoundInProof‖ := norm_pos_iff.mpr ha.2.1
    obtain ⟨τ, hτ1, hτ2, k, hki, hLeAntisymmIdentity_3, hkle⟩ := normNeCoeff L hMulBoundEqNormPosIff hab hij hi hj
    have hτ : IntegralIdentityLogCondition c 0 τ := by
      refine ⟨Or.inr rfl, norm_pos_iff.mp (hMulBoundEqNormPosIff.trans hτ1), hτ2.trans hb.2.2.1, ?_⟩
      have := ha.2.2.2
      rw [hmax] at this ⊢
      exact this.trans hτ1
    obtain ⟨d', hd'⟩ := hdom τ hτ (ha1Impl.trans hτ1.le) (hτ2.trans_le hb2).le
    by_cases hdi : d' = i
    · subst hdi
      exact absurd hLeAntisymmIdentity_3 (hd' k hki).ne
    · exact absurd (hkle d') (not_le.mpr (hd' i (Ne.symm hdi)))
  have hValuationIff : ∀ s, IntegralIdentityLogCondition c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      ∀ k, k ≠ d0 → ‖L.coeff k‖ * ‖s‖ ^ k < ‖L.coeff d0‖ * ‖s‖ ^ d0 := by
    intro s hs h1 h2
    obtain ⟨d, hd⟩ := hdom s hs h1 h2
    by_cases hdd : d = d0
    · subst hdd
      exact hd
    exfalso
    rcases lt_trichotomy ‖s0‖ ‖s‖ with h | h | h
    · exact key s0 s d0 d hs0 h01Impl hs h2 h (Ne.symm hdd) hd0Impl hd
    · have ha := hd d0 (Ne.symm hdd)
      have hb := hd0Impl d hdd
      rw [h] at hb
      exact lt_asymm ha hb
    · exact key s s0 d d0 hs h1 hs0 hAddSubgroupBound h hdd hd hd0Impl
  have hL0Impl : L.coeff d0 ≠ 0 := by
    intro h0
    have := hd0Impl (d0 + 1) (by omega)
    rw [h0, norm_zero, zero_mul] at this
    exact absurd this (not_lt.mpr (by positivity))
  refine ⟨L.coeff d0, hL0Impl, (d0 : ℤ) - m, fun s hs h1 h2 => ?_⟩
  have hsn : s ≠ 0 := hs.2.1
  have hw := hvImpl 0 s hs
  have hκ : algebraMap _ F (L.coeff d0) ≠ 0 := by simpa using hL0Impl
  have hden : algebraMap _ F (L.coeff d0) * z ^ d0 ≠ 0 := mul_ne_zero hκ (pow_ne_zero _ hz)
  have heq : aeval z L / z ^ m / (algebraMap _ F (L.coeff d0) * z ^ ((d0 : ℤ) - m)) - 1 =
      aeval z (L - C (L.coeff d0) * X ^ d0) / (algebraMap _ F (L.coeff d0) * z ^ d0) := by
    rw [zpow_sub₀ hz, zpow_natCast, zpow_natCast]
    simp only [map_sub, map_mul, aeval_C, map_pow, aeval_X]
    field_simp
  rw [heq, iffMapDivDivLtOne _ hden, map_mul, map_pow, algebraMapIdentity_473 hw hsn,
    show v 0 s (algebraMap _ F (L.coeff d0)) * v 0 s (algebraMap _ F s) ^ d0 =
      v 0 s (algebraMap _ F (L.coeff d0 * s ^ d0)) by rw [map_mul, map_pow, map_mul, map_pow],
    aevalIffCoeff_2 hw hsn _ (mul_ne_zero hL0Impl (pow_ne_zero _ hsn))]
  intro N
  rw [coeff_sub, coeff_C_mul_X_pow, norm_mul, norm_pow]
  by_cases hN : N = d0
  · subst hN
    rw [if_pos rfl, sub_self, norm_zero, zero_mul]
    exact mul_pos (norm_pos_iff.mpr hL0Impl) (pow_pos (norm_pos_iff.mpr hsn) _)
  · rw [if_neg hN, sub_zero]
    exact hValuationIff s hs h1 h2 N hN

theorem withZeroNeZeroIffExistsLt_4 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h : logLeNatAbs γ < logLeNatAbs δ) :
    γ < δ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  have hx : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [logLeNatAbs]
  have hy : logLeNatAbs (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by
    simp [logLeNatAbs]
  rw [hx, hy] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl h

theorem algebraMapDistinct_29 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) {t : PadicAlgCl p} (ht : t ≠ 0) :
    w (algebraMap _ F t) ≠ 0 ∧ logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖ :=
  ⟨(Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero (algebraMap _ F)).mpr ht), hw.2.1 t⟩

theorem pushNotLe_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) {r1 r2 : ℝ} (g : F)
    (hIcoInclusion : PadicAlgClMaxCondition z c v r1 r2 g) {a ρ σ : PadicAlgCl p} (hρ : IntegralIdentityLogCondition c a ρ)
    (hσ : IntegralIdentityLogCondition c a σ) (hNormBound_2 : ‖σ‖ ≤ ‖ρ‖) (hm : r1 = 0 ∨ ‖ρ‖ ≤ ‖a‖)
    (algebraMapInProof_148 : r1 ≤ max ‖a‖ ‖ρ‖) (algebraMapInProof_151 : max ‖a‖ ‖ρ‖ ≤ r2) (hσ1 : r1 ≤ max ‖a‖ ‖σ‖)
    (hσ2 : max ‖a‖ ‖σ‖ ≤ r2) : v a σ g ≤ v a ρ g := by
  by_contra hlt
  push Not at hlt
  have hg0 : v a σ g ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  obtain ⟨ε, hε0, hPresheafIdentity⟩ :=
    NormedField.exists_norm_lt (PadicAlgCl p) (Real.exp_pos (logLeNatAbs (v a σ g)))
  have hε : ε ≠ 0 := norm_pos_iff.mp hε0
  have differentiableOnEqExp : Real.log ‖ε‖ < logLeNatAbs (v a σ g) := (Real.log_lt_iff_lt_exp hε0).mpr hPresheafIdentity
  have hPowLePowIffLeftIdentity_2 : v a σ (algebraMap _ F ε) < v a σ g := by
    obtain ⟨h1, h2⟩ := algebraMapDistinct_29 (hvImpl a σ hσ) hε
    exact withZeroNeZeroIffExistsLt_4 h1 hg0 (by rw [h2]; exact differentiableOnEqExp)
  have hInvAntiIdentity_2 : v a ρ (algebraMap _ F ε) < v a σ g := by
    obtain ⟨h1, h2⟩ := algebraMapDistinct_29 (hvImpl a ρ hρ) hε
    exact withZeroNeZeroIffExistsLt_4 h1 hg0 (by rw [h2]; exact differentiableOnEqExp)
  obtain ⟨L, m, hm0, hL⟩ := hIcoInclusion ε hε
  have realInProof_59 : m = 0 ∨ ‖ρ‖ ≤ ‖a‖ := hm.imp hm0 id
  have hG := aevalBound_11 hE hvImpl L m hσ hρ hNormBound_2 realInProof_59
  have h1 := hL a σ hσ hσ1 hσ2
  have h2 := hL a ρ hρ algebraMapInProof_148 algebraMapInProof_151
  have hMulEqLeTrans_3 : v a ρ (aeval z L / z ^ m) ≤
      max (v a ρ g) (v a ρ (g - aeval z L / z ^ m)) := by
    have := Valuation.map_sub (v a ρ) g (g - aeval z L / z ^ m)
    simpa using this
  have finiteIndexInProof_21 : v a σ g ≤
      max (v a σ (g - aeval z L / z ^ m)) (v a σ (aeval z L / z ^ m)) := by
    have := Valuation.map_add (v a σ) (g - aeval z L / z ^ m) (aeval z L / z ^ m)
    simpa using this
  have hlast : max (v a σ (g - aeval z L / z ^ m)) (v a σ (aeval z L / z ^ m)) < v a σ g :=
    max_lt (lt_of_le_of_lt h1 hPowLePowIffLeftIdentity_2)
      (lt_of_le_of_lt (hG.trans hMulEqLeTrans_3) (max_lt hlt (lt_of_le_of_lt h2 hInvAntiIdentity_2)))
  exact lt_irrefl _ (lt_of_le_of_lt finiteIndexInProof_21 hlast)

theorem normZeroOnePosLe {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a)) (g : F)
    (hg : ∀ b, subalgebraInProof c b → u b g ≤ 1) {a ρ σ : PadicAlgCl p} (hρ : IntegralIdentityLogCondition c a ρ) (hσ : IntegralIdentityLogCondition c a σ)
    (hNormBound_2 : ‖σ‖ ≤ ‖ρ‖) (hinImpl : c = 0 ∨ (‖σ‖ < ‖a‖ ∧ ‖ρ‖ ≤ ‖a‖)) : v a σ g ≤ v a ρ g := by
  by_cases hc0 : c = 0
  · have ha1Impl : ‖a‖ < 1 := by
      rcases hρ.1 with h | h
      · exact h.1
      · rw [h, norm_zero]
        exact one_pos
    have h0 : (0 : ℝ) ≤ max ‖a‖ ‖ρ‖ := le_max_of_le_left (norm_nonneg a)
    have hIcoInclusion := padicAlgClAlgebraMap hE hvImpl hu le_rfl h0 (max_lt ha1Impl hρ.2.2.1) (Or.inl hc0) g
      (fun b hb _ _ => hg b hb)
    exact pushNotLe_2 hE hvImpl g hIcoInclusion hρ hσ hNormBound_2 (Or.inl rfl) h0 le_rfl
      (le_max_of_le_left (norm_nonneg a)) (max_le_max le_rfl hNormBound_2)
  · obtain ⟨hAdjoinRootIdentity, hTsupportEqBallSubsetBall⟩ := hinImpl.resolve_left hc0
    have ha : subalgebraInProof c a := hρ.1.resolve_right (fun h => by
      rw [h, norm_zero] at hAdjoinRootIdentity
      exact absurd hAdjoinRootIdentity (not_lt.mpr (norm_nonneg _)))
    have e1 : max ‖a‖ ‖ρ‖ = ‖a‖ := max_eq_left hTsupportEqBallSubsetBall
    have e2 : max ‖a‖ ‖σ‖ = ‖a‖ := max_eq_left hAdjoinRootIdentity.le
    have hIcoInclusion := padicAlgClAlgebraMap hE hvImpl hu (norm_nonneg a) le_rfl ha.1
      (Or.inr (ha.2.resolve_left hc0)) g (fun b hb _ _ => hg b hb)
    exact pushNotLe_2 hE hvImpl g hIcoInclusion hρ hσ hNormBound_2 (Or.inr hTsupportEqBallSubsetBall) e1.ge e1.le e2.ge e2.le

theorem withZeroNeZeroIffExistsLe_4 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : logLeNatAbs γ ≤ logLeNatAbs δ)
    (h2 : primrecSucc γ = 0) (h3 : primrecSucc δ = 0) : γ ≤ δ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  have hLogLeLx : logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [logLeNatAbs]
  have hLogBound_51 : logLeNatAbs (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by
    simp [logLeNatAbs]
  have subringIdentity_59 : primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [primrecSucc]
  have hPrimrecSuccEqZero_6 : primrecSucc (y : Γ) = -(ofLex (Multiplicative.toAdd y)).2 := by
    simp [primrecSucc]
  rw [hLogLeLx, hLogBound_51] at h1
  rw [subringIdentity_59, neg_eq_zero] at h2
  rw [hPrimrecSuccEqZero_6, neg_eq_zero] at h3
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h1.lt_or_eq with h | h
  · left
    exact h
  · right
    exact ⟨h, by simp [h2, h3]⟩

theorem algebraMapBound_41 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w w' : Valuation F Γ} (hw : ∀ g, primrecSucc (w g) = 0)
    (hwl : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖)
    (hw' : ∀ g, primrecSucc (w' g) = 0)
    (padicAlgClAlgebraMap_3 : ∀ t : PadicAlgCl p, logLeNatAbs (w' (algebraMap _ F t)) = Real.log ‖t‖)
    {t t' : PadicAlgCl p} (h : ‖t‖ ≤ ‖t'‖) :
    w (algebraMap _ F t) ≤ w' (algebraMap _ F t') := by
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero]
    exact zero_le
  have ht' : t' ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact ht (norm_le_zero_iff.mp h)
  apply withZeroNeZeroIffExistsLe_4 ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht))
    ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht')) _ (hw _) (hw' _)
  rw [hwl, padicAlgClAlgebraMap_3]
  exact Real.log_le_log (norm_pos_iff.mpr ht) h

theorem algebraMapLtOne_30 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w : Valuation F Γ} (hw : ∀ g, primrecSucc (w g) = 0)
    (hwl : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (h : ‖t‖ < 1) : w (algebraMap _ F t) < 1 := by
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero]
    exact zero_lt_one
  rw [iffWithZeroNeZeroIffExists ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht)) (hw _), hwl]
  exact Real.log_neg (norm_pos_iff.mpr ht) h

theorem oneLeAlgebraMap_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w : Valuation F Γ} (hw : ∀ g, primrecSucc (w g) = 0)
    (hwl : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (h : 1 ≤ ‖t‖) : 1 ≤ w (algebraMap _ F t) := by
  have e := algebraMapBound_41 hw hwl hw hwl (t := 1) (t' := t) (by rw [norm_one]; exact h)
  rwa [map_one, Valuation.map_one] at e

theorem algebraMapIdentity_377 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η 0 s w) (hs : s ≠ 0) : w z = w (algebraMap _ F s) := by
  have e := hw.2.2.1 X
  rw [aeval_X, map_zero, sub_zero, support_X, Finset.sup_singleton, coeff_X_one, map_one,
    Valuation.map_one, map_div₀] at e
  have hs' : w (algebraMap _ F s) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hs)
  exact (div_eq_one_iff_eq hs').mp e

theorem algebraMapLeAeval_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η 0 s w) (P : (PadicAlgCl p)[X]) (n : ℕ) (hn : P.coeff n ≠ 0) :
    w (algebraMap _ F (P.coeff n)) ≤ w (aeval (z / algebraMap _ F s) P) := by
  have e := hw.2.2.1 P
  rw [map_zero, sub_zero] at e
  rw [e]
  exact Finset.le_sup (f := fun n => w (algebraMap _ F (P.coeff n))) (mem_support_iff.mpr hn)

theorem r1LeAeval {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} (L : (PadicAlgCl p)[X]) (m : ℕ) {r1 : ℝ}
    (hr : 0 < r1) :
    ∃ β : PadicAlgCl p, 1 ≤ ‖β‖ ∧ ∀ (s : PadicAlgCl p) (w : Valuation F Γ),
      MvPolynomialCardCondition_27 z η 0 s w → s ≠ 0 → ‖s‖ < 1 → r1 ≤ ‖s‖ →
        w (aeval z L / z ^ m) ≤ w (algebraMap _ F β) := by
  obtain ⟨hValuePos_27, filterInProof_54⟩ := NormedField.exists_lt_norm (PadicAlgCl p)
    (1 + ∑ i ∈ Finset.range (L.natDegree + 1), ‖L.coeff i‖)
  obtain ⟨hAevalEqDFunLike, hAddBound_15⟩ := NormedField.exists_lt_norm (PadicAlgCl p) (1 + r1⁻¹)
  have hsum : 0 ≤ ∑ i ∈ Finset.range (L.natDegree + 1), ‖L.coeff i‖ :=
    Finset.sum_nonneg fun i _ => norm_nonneg _
  have hr' : 0 ≤ r1⁻¹ := inv_nonneg.mpr hr.le
  refine ⟨hValuePos_27 * hAevalEqDFunLike ^ m, ?_, ?_⟩
  · rw [norm_mul, norm_pow]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  intro s w hw hs hs1 hrs
  have hz := algebraMapIdentity_377 hw hs
  have hP : w (aeval z L) ≤ w (algebraMap _ F hValuePos_27) := by
    rw [aeval_eq_sum_range]
    apply Valuation.map_sum_le
    intro i hi
    rw [Algebra.smul_def, map_mul, map_pow, hz]
    have h1 : w (algebraMap _ F s) ^ i ≤ 1 := pow_le_one' (algebraMapLtOne_30 hw.1 hw.2.1 hs1).le i
    apply mul_le_one' _ h1
    apply algebraMapBound_41 hw.1 hw.2.1 hw.1 hw.2.1
    have : ‖L.coeff i‖ ≤ ∑ i ∈ Finset.range (L.natDegree + 1), ‖L.coeff i‖ :=
      Finset.single_le_sum (f := fun i => ‖L.coeff i‖) (fun i _ => norm_nonneg _) hi
    linarith
  have hZImpl : w z⁻¹ ≤ w (algebraMap _ F hAevalEqDFunLike) := by
    rw [map_inv₀, hz, ← map_inv₀, ← map_inv₀]
    apply algebraMapBound_41 hw.1 hw.2.1 hw.1 hw.2.1
    rw [norm_inv]
    have : ‖s‖⁻¹ ≤ r1⁻¹ := inv_anti₀ hr hrs
    linarith
  have e : w (algebraMap _ F (hValuePos_27 * hAevalEqDFunLike ^ m)) =
      w (algebraMap _ F hValuePos_27) * w (algebraMap _ F hAevalEqDFunLike) ^ m := by
    rw [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow]
  rw [e, div_eq_mul_inv, ← inv_pow, Valuation.map_mul, Valuation.map_pow]
  exact mul_le_mul' hP (pow_le_pow_left' hZImpl m)

theorem mulLtOne_15 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (ha : w (a - 1) < 1) (hb : w (b - 1) < 1) : w (a * b - 1) < 1 := by
  have e : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ha) hb
  rw [map_mul]
  exact Left.mul_lt_one_of_lt_of_le ha hb.le

theorem algebraMapLtOne_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a)) (g : F)
    (hg : g ≠ 0) {r1 r2 : ℝ} (h1 : 0 < r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1)
    (h0 : ∀ b, subalgebraInProof c b → r1 ≤ ‖b‖ → ‖b‖ ≤ r2 → primrecSucc (u b g) = 0) :
    (∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ, ∀ s, IntegralIdentityLogCondition c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s (g / (algebraMap _ F κ * z ^ k) - 1) < 1) ∧
    ∀ (κ : PadicAlgCl p) (k : ℤ) (s0 : PadicAlgCl p), IntegralIdentityLogCondition c 0 s0 → r1 ≤ ‖s0‖ → ‖s0‖ ≤ r2 →
      v 0 s0 (g / (algebraMap _ F κ * z ^ k) - 1) < 1 →
      ∀ s, IntegralIdentityLogCondition c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 → v 0 s (g / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
  have hmax : ∀ s : PadicAlgCl p, max ‖(0 : PadicAlgCl p)‖ ‖s‖ = ‖s‖ := fun s => by
    rw [norm_zero]
    exact max_eq_right (norm_nonneg _)
  have hu1 : ∀ b, subalgebraInProof c b → r1 ≤ ‖b‖ → ‖b‖ ≤ r2 → u b g = 1 := fun b hb hb1 hb2 =>
    oneIdentity_341 ((Valuation.ne_zero_iff _).mpr hg) ((hu b hb).1.1 g) (h0 b hb hb1 hb2)
  have hTotalDegreeLeG := padicAlgClAlgebraMap hE hvImpl hu h1.le h12 h2 hc g (fun b hb hb1 hb2 => (hu1 b hb hb1 hb2).le)
  have coeffReverse := padicAlgClAlgebraMap hE hvImpl hu h1.le h12 h2 hc g⁻¹ (fun b hb hb1 hb2 => by
    rw [map_inv₀, hu1 b hb hb1 hb2, inv_one])
  obtain ⟨L1, m1, -, hL1Impl⟩ := hTotalDegreeLeG 1 one_ne_zero
  obtain ⟨M1Impl, n1, -, hM1⟩ := coeffReverse 1 one_ne_zero
  obtain ⟨hAevalEqDFunLike, hAddBound_15, hB1⟩ := r1LeAeval (z := z) (η := η) L1 m1 h1
  obtain ⟨hCardEqPolynomialIdentity, hBBound_7, hB2⟩ := r1LeAeval (z := z) (η := η) M1Impl n1 h1
  have hβ : 1 ≤ ‖hAevalEqDFunLike * hCardEqPolynomialIdentity‖ := by
    rw [norm_mul]
    exact one_le_mul_of_one_le_of_one_le hAddBound_15 hBBound_7
  have hNormEqBy_59 : ‖hAevalEqDFunLike‖ ≤ ‖hAevalEqDFunLike * hCardEqPolynomialIdentity‖ := by
    rw [norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) hBBound_7
  have hNormEqBy_37 : ‖hCardEqPolynomialIdentity‖ ≤ ‖hAevalEqDFunLike * hCardEqPolynomialIdentity‖ := by
    rw [norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hAddBound_15
  have hgB : ∀ s, IntegralIdentityLogCondition c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s g ≤ v 0 s (algebraMap _ F (hAevalEqDFunLike * hCardEqPolynomialIdentity)) ∧
        v 0 s g⁻¹ ≤ v 0 s (algebraMap _ F (hAevalEqDFunLike * hCardEqPolynomialIdentity)) := by
    intro s hs hs1 hs2Impl
    have hw := hvImpl 0 s hs
    have hs1' : r1 ≤ max ‖(0 : PadicAlgCl p)‖ ‖s‖ := by rw [hmax]; exact hs1
    have hs2' : max ‖(0 : PadicAlgCl p)‖ ‖s‖ ≤ r2 := by rw [hmax]; exact hs2Impl
    have lamInProof_88 : v 0 s (algebraMap _ F (1 : PadicAlgCl p)) ≤ v 0 s (algebraMap _ F (hAevalEqDFunLike * hCardEqPolynomialIdentity)) :=
      algebraMapBound_41 hw.1 hw.2.1 hw.1 hw.2.1 (by rw [norm_one]; exact hβ)
    constructor
    · have e : g = (g - aeval z L1 / z ^ m1) + aeval z L1 / z ^ m1 := by ring
      rw [e]
      apply Valuation.map_add_le _ ((hL1Impl 0 s hs hs1' hs2').trans lamInProof_88)
      exact (hB1 s _ hw hs.2.1 hs.2.2.1 hs1).trans
        (algebraMapBound_41 hw.1 hw.2.1 hw.1 hw.2.1 hNormEqBy_59)
    · have e : g⁻¹ = (g⁻¹ - aeval z M1Impl / z ^ n1) + aeval z M1Impl / z ^ n1 := by ring
      rw [e]
      apply Valuation.map_add_le _ ((hM1 0 s hs hs1' hs2').trans lamInProof_88)
      exact (hB2 s _ hw hs.2.1 hs.2.2.1 hs1).trans
        (algebraMapBound_41 hw.1 hw.2.1 hw.1 hw.2.1 hNormEqBy_37)
  obtain ⟨ackBound_4, kInProof, algebraMapInProof_148⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have filterInProof_54 : hAevalEqDFunLike * hCardEqPolynomialIdentity ≠ 0 := by
    intro h
    rw [h, norm_zero] at hβ
    linarith
  have hε0 : ackBound_4 / (hAevalEqDFunLike * hCardEqPolynomialIdentity) ≠ 0 := div_ne_zero (norm_pos_iff.mp kInProof) filterInProof_54
  have hLe_100 : ‖ackBound_4 / (hAevalEqDFunLike * hCardEqPolynomialIdentity) * (hAevalEqDFunLike * hCardEqPolynomialIdentity)‖ < 1 := by
    rw [div_mul_cancel₀ _ filterInProof_54]
    exact algebraMapInProof_148
  have hMulLeOfLeOneLeftIdentity : ‖ackBound_4 / (hAevalEqDFunLike * hCardEqPolynomialIdentity)‖ ≤ ‖hAevalEqDFunLike * hCardEqPolynomialIdentity‖ := by
    rw [norm_div]
    calc ‖ackBound_4‖ / ‖hAevalEqDFunLike * hCardEqPolynomialIdentity‖ ≤ ‖ackBound_4‖ := div_le_self (norm_nonneg _) hβ
      _ ≤ ‖hAevalEqDFunLike * hCardEqPolynomialIdentity‖ := by linarith
  obtain ⟨L, m, -, hL⟩ := hTotalDegreeLeG _ hε0
  obtain ⟨M, n, -, hM⟩ := coeffReverse _ hε0
  have key : ∀ s, IntegralIdentityLogCondition c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s ((g - aeval z L / z ^ m) * (aeval z M / z ^ n)) < 1 ∧
        v 0 s (g * (aeval z M / z ^ n - g⁻¹)) < 1 := by
    intro s hs hs1 hs2Impl
    have hw := hvImpl 0 s hs
    have hB := hgB s hs hs1 hs2Impl
    have hs1' : r1 ≤ max ‖(0 : PadicAlgCl p)‖ ‖s‖ := by rw [hmax]; exact hs1
    have hs2' : max ‖(0 : PadicAlgCl p)‖ ‖s‖ ≤ r2 := by rw [hmax]; exact hs2Impl
    have eL := hL 0 s hs hs1' hs2'
    have mulBoundInProof_3 := hM 0 s hs hs1' hs2'
    have hAlgebraMapEqBy_74 : v 0 s (algebraMap _ F (ackBound_4 / (hAevalEqDFunLike * hCardEqPolynomialIdentity))) * v 0 s (algebraMap _ F (hAevalEqDFunLike * hCardEqPolynomialIdentity)) < 1 := by
      rw [← Valuation.map_mul, ← map_mul]
      exact algebraMapLtOne_30 hw.1 hw.2.1 hLe_100
    have flipCondition_12 : v 0 s (aeval z M / z ^ n) ≤ v 0 s (algebraMap _ F (hAevalEqDFunLike * hCardEqPolynomialIdentity)) := by
      have e : aeval z M / z ^ n = g⁻¹ - (g⁻¹ - aeval z M / z ^ n) := by ring
      rw [e]
      exact Valuation.map_sub_le _ hB.2 (mulBoundInProof_3.trans (algebraMapBound_41 hw.1 hw.2.1 hw.1 hw.2.1 hMulLeOfLeOneLeftIdentity))
    constructor
    · rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_mul' eL flipCondition_12) hAlgebraMapEqBy_74
    · rw [Valuation.map_mul, mul_comm, Valuation.map_sub_swap]
      exact lt_of_le_of_lt (mul_le_mul' mulBoundInProof_3 hB.1) hAlgebraMapEqBy_74
  have hlocMon : ∀ s, IntegralIdentityLogCondition c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s (aeval z L / z ^ m * (aeval z M / z ^ n) - 1) < 1 := by
    intro s hs hs1 hs2Impl
    have e : aeval z L / z ^ m * (aeval z M / z ^ n) - 1 =
        -((g - aeval z L / z ^ m) * (aeval z M / z ^ n)) + g * (aeval z M / z ^ n - g⁻¹) := by
      rw [mul_sub g, mul_inv_cancel₀ hg]
      ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ (key s hs hs1 hs2Impl).2
    rw [Valuation.map_neg]
    exact (key s hs hs1 hs2Impl).1
  have colIdentityMemValuationSubring : ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ, ∀ s, IntegralIdentityLogCondition c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s (g / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
    obtain ⟨κ, hκ, k, hk⟩ := normLeAeval_2 hE hvImpl L M m n hlocMon
    refine ⟨κ, hκ, k, ?_⟩
    intro s hs hs1 hs2Impl
    have h11Impl := Valuation.map_eq_of_sub_lt (v 0 s)
      (x := 1) (y := aeval z L / z ^ m * (aeval z M / z ^ n))
      (by rw [Valuation.map_one]; exact hlocMon s hs hs1 hs2Impl)
    rw [Valuation.map_one] at h11Impl
    have hBlockTriangularEqBy : aeval z L / z ^ m ≠ 0 := by
      intro h
      rw [h, zero_mul, Valuation.map_zero] at h11Impl
      exact zero_ne_one h11Impl
    have flipCondition_12 : aeval z M / z ^ n ≠ 0 := by
      intro h
      rw [h, mul_zero, Valuation.map_zero] at h11Impl
      exact zero_ne_one h11Impl
    have hA : v 0 s (g / (aeval z L / z ^ m) - 1) < 1 := by
      have e : g / (aeval z L / z ^ m) - 1 = (g - aeval z L / z ^ m) * (aeval z M / z ^ n) /
          (aeval z L / z ^ m * (aeval z M / z ^ n)) := by
        rw [mul_div_mul_right _ _ flipCondition_12, sub_div, div_self hBlockTriangularEqBy]
      rw [e, map_div₀, h11Impl, div_one]
      exact (key s hs hs1 hs2Impl).1
    have e : g / (algebraMap _ F κ * z ^ k) =
        g / (aeval z L / z ^ m) * (aeval z L / z ^ m / (algebraMap _ F κ * z ^ k)) := by
      rw [div_mul_div_comm, mul_comm g, mul_div_mul_left _ _ hBlockTriangularEqBy]
    rw [e]
    exact mulLtOne_15 _ hA (hk s hs hs1 hs2Impl)
  refine ⟨colIdentityMemValuationSubring, ?_⟩
  obtain ⟨realInProof_50, hOneStrictBound_3, k1Impl, hk1Impl⟩ := colIdentityMemValuationSubring
  intro κ k s0 hs0 hSubNeSubNeZero hSmallIdentity_3 hk0Impl s hs hs1 hs2Impl
  have hw0 := hvImpl 0 s0 hs0
  have hw := hvImpl 0 s hs
  have hz0Impl : z ≠ 0 := by
    intro h
    have e := algebraMapIdentity_377 hw0 hs0.2.1
    rw [h, Valuation.map_zero] at e
    exact ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hs0.2.1)) e.symm
  have hκ : κ ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at hk0Impl
    exact lt_irrefl _ hk0Impl
  have hq : g / (algebraMap _ F κ * z ^ k) =
      g / (algebraMap _ F realInProof_50 * z ^ k1Impl) * (algebraMap _ F (realInProof_50 / κ) * z ^ (k1Impl - k)) := by
    have h1 : algebraMap _ F κ ≠ 0 := (_root_.map_ne_zero _).mpr hκ
    have h2 : algebraMap _ F realInProof_50 ≠ 0 := (_root_.map_ne_zero _).mpr hOneStrictBound_3
    have h3 : z ^ k ≠ 0 := zpow_ne_zero _ hz0Impl
    have h4 : z ^ k1Impl ≠ 0 := zpow_ne_zero _ hz0Impl
    rw [zpow_sub₀ hz0Impl, map_div₀]
    field_simp
  have hb0Impl := hk1Impl s0 hs0 hSubNeSubNeZero hSmallIdentity_3
  have hUbImpl : v 0 s0 (g / (algebraMap _ F realInProof_50 * z ^ k1Impl)) = 1 := by
    have := Valuation.map_eq_of_sub_lt (v 0 s0) (x := 1)
      (y := g / (algebraMap _ F realInProof_50 * z ^ k1Impl)) (by rw [Valuation.map_one]; exact hb0Impl)
    rwa [Valuation.map_one] at this
  have hq1Impl : v 0 s0 (algebraMap _ F (realInProof_50 / κ) * z ^ (k1Impl - k) - 1) < 1 := by
    have e : g / (algebraMap _ F realInProof_50 * z ^ k1Impl) *
        (algebraMap _ F (realInProof_50 / κ) * z ^ (k1Impl - k) - 1) =
        (g / (algebraMap _ F κ * z ^ k) - 1) - (g / (algebraMap _ F realInProof_50 * z ^ k1Impl) - 1) := by
      rw [hq]
      ring
    have e2 := congrArg (v 0 s0) e
    rw [Valuation.map_mul, hUbImpl, one_mul] at e2
    rw [e2, sub_eq_add_neg]
    refine Valuation.map_add_lt _ hk0Impl ?_
    rw [Valuation.map_neg]
    exact hb0Impl
  have hPadicAlgCl_7 := algebraMapIdentity_377 hw0 hs0.2.1
  have hAlgebraMapNeRoot_10 : algebraMap _ F s0 ≠ 0 := (_root_.map_ne_zero _).mpr hs0.2.1
  have hj : k1Impl - k = 0 := by
    rcases lt_trichotomy (k1Impl - k) 0 with hneg | hzeroImpl | hpos
    · exfalso
      obtain ⟨j, hj⟩ := Int.exists_eq_neg_ofNat hneg.le
      have hj0 : j ≠ 0 := by
        rintro rfl
        simp at hj
        omega
      have e : (algebraMap _ F (realInProof_50 / κ) * z ^ (k1Impl - k) - 1) * z ^ j =
          -aeval (z / algebraMap _ F s0) (C (s0 ^ j) * X ^ j - C (realInProof_50 / κ)) := by
        rw [hj, zpow_neg, zpow_natCast]
        simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, div_pow]
        field_simp
        ring
      have hc := algebraMapLeAeval_2 hw0 (C (s0 ^ j) * X ^ j - C (realInProof_50 / κ)) j (by
        rw [coeff_sub, coeff_C_mul_X_pow, if_pos rfl, coeff_C, if_neg hj0, sub_zero]
        exact pow_ne_zero _ hs0.2.1)
      rw [coeff_sub, coeff_C_mul_X_pow, if_pos rfl, coeff_C, if_neg hj0, sub_zero, map_pow,
        Valuation.map_pow, ← hPadicAlgCl_7, ← Valuation.map_pow] at hc
      have e2 := congrArg (v 0 s0) e
      rw [Valuation.map_neg, Valuation.map_mul] at e2
      rw [← e2] at hc
      have hzjImpl : v 0 s0 (z ^ j) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hz0Impl)
      have := mul_le_mul' (le_of_lt hq1Impl) (le_refl (v 0 s0 (z ^ j)))
      rw [one_mul] at this
      have hle := le_antisymm this hc
      have h1Impl : v 0 s0 (algebraMap _ F (realInProof_50 / κ) * z ^ (k1Impl - k) - 1) = 1 := by
        have := mul_right_cancel₀ hzjImpl (hle.trans (one_mul _).symm)
        exact this
      rw [h1Impl] at hq1Impl
      exact lt_irrefl _ hq1Impl
    · exact hzeroImpl
    · exfalso
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hpos.le
      have hj0 : j ≠ 0 := by
        rintro rfl
        simp at hj
        omega
      have e : algebraMap _ F (realInProof_50 / κ) * z ^ (k1Impl - k) - 1 =
          aeval (z / algebraMap _ F s0) (C (realInProof_50 / κ * s0 ^ j) * X ^ j - 1) := by
        rw [hj, zpow_natCast]
        simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, div_pow, map_one]
        field_simp
      have hc := algebraMapLeAeval_2 hw0 (C (realInProof_50 / κ * s0 ^ j) * X ^ j - 1) 0 (by
        rw [coeff_sub, coeff_C_mul_X_pow, if_neg (Ne.symm hj0), coeff_one_zero]
        norm_num)
      rw [coeff_sub, coeff_C_mul_X_pow, if_neg (Ne.symm hj0), coeff_one_zero, zero_sub,
        map_neg, Valuation.map_neg, map_one, Valuation.map_one, ← e] at hc
      exact absurd hq1Impl (not_lt.mpr hc)
  rw [hj, zpow_zero, mul_one] at hq hq1Impl
  rw [← map_one (algebraMap (PadicAlgCl p) F), ← map_sub] at hq1Impl
  have hn : ‖realInProof_50 / κ - 1‖ < 1 := by
    by_contra hcon
    have := oneLeAlgebraMap_3 hw0.1 hw0.2.1 (not_lt.mp hcon)
    exact absurd hq1Impl (not_lt.mpr this)
  have hqs : v 0 s (algebraMap _ F (realInProof_50 / κ) - 1) < 1 := by
    rw [← map_one (algebraMap (PadicAlgCl p) F), ← map_sub]
    exact algebraMapLtOne_30 hw.1 hw.2.1 hn
  rw [hq]
  exact mulLtOne_15 _ (hk1Impl s hs hs1 hs2Impl) hqs

end normLtAlgebraMap_3

theorem normLtAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a)) {a : PadicAlgCl p} (ha : subalgebraInProof c a)
    (g : F) (hg : g ≠ 0) : ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧
      (∀ ρ, IntegralIdentityLogCondition c a ρ → ‖ρ‖ < r →
        v a ρ (g / (algebraMap _ F κ * (z - algebraMap _ F a) ^ primrecSucc (u a g)) - 1) < 1) ∧
      u a (g / (algebraMap _ F κ * (z - algebraMap _ F a) ^ primrecSucc (u a g)) - 1) < 1 := by
  exact normLtAlgebraMap_3.normLtAlgebraMap_4 hE hvImpl hu ha g hg

theorem padicAlgClLe {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a)) (g : F)
    (hg : ∀ b, subalgebraInProof c b → u b g ≤ 1) {a ρ σ : PadicAlgCl p} (hρ : IntegralIdentityLogCondition c a ρ) (hσ : IntegralIdentityLogCondition c a σ)
    (hNormBound_2 : ‖σ‖ ≤ ‖ρ‖) (hinImpl : c = 0 ∨ (‖σ‖ < ‖a‖ ∧ ‖ρ‖ ≤ ‖a‖)) : v a σ g ≤ v a ρ g := by
  exact normLtAlgebraMap_3.normZeroOnePosLe hE hvImpl hu g hg hρ hσ hNormBound_2 hinImpl

theorem algebraMapDistinct_16 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a)) (g : F)
    (hg : g ≠ 0) {ρ : PadicAlgCl p} (hρ : IntegralIdentityLogCondition c 0 ρ)
    (h0 : ∀ b, subalgebraInProof c b → ‖b‖ = ‖ρ‖ → primrecSucc (u b g) = 0) : ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ,
      v 0 ρ (g / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
  have hc : c = 0 ∨ ‖c‖ < ‖ρ‖ := by
    right
    have h := hρ.2.2.2
    rwa [norm_zero, max_eq_right (norm_nonneg _)] at h
  obtain ⟨⟨κ, hκ, k, hallImpl⟩, -⟩ := normLtAlgebraMap_3.algebraMapLtOne_6 hE hvImpl hu g hg
    (norm_pos_iff.mpr hρ.2.1) le_rfl hρ.2.2.1 hc (fun b hb h1 h2 => h0 b hb (le_antisymm h2 h1))
  exact ⟨κ, hκ, k, hallImpl ρ hρ le_rfl le_rfl⟩

theorem algebraMapLtOne_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ))
    (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a)) (g : F)
    (hg : g ≠ 0) {ρ σ : PadicAlgCl p} (hρ : IntegralIdentityLogCondition c 0 ρ) (hσ : IntegralIdentityLogCondition c 0 σ)
    (h0 : ∀ b, subalgebraInProof c b → min ‖ρ‖ ‖σ‖ ≤ ‖b‖ → ‖b‖ ≤ max ‖ρ‖ ‖σ‖ → primrecSucc (u b g) = 0)
    {κ : PadicAlgCl p} {k : ℤ} (hk : v 0 ρ (g / (algebraMap _ F κ * z ^ k) - 1) < 1) :
    v 0 σ (g / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
  have hc : c = 0 ∨ ‖c‖ < min ‖ρ‖ ‖σ‖ := by
    right
    have h1 := hρ.2.2.2
    have h2 := hσ.2.2.2
    rw [norm_zero, max_eq_right (norm_nonneg _)] at h1 h2
    exact lt_min h1 h2
  obtain ⟨-, htrImpl⟩ := normLtAlgebraMap_3.algebraMapLtOne_6 hE hvImpl hu g hg
    (lt_min (norm_pos_iff.mpr hρ.2.1) (norm_pos_iff.mpr hσ.2.1)) min_le_max
    (max_lt hρ.2.2.1 hσ.2.2.1) hc h0
  exact htrImpl κ k ρ hρ (min_le_left _ _) (le_max_left _ _) hk σ hσ (min_le_right _ _)
    (le_max_right _ _)

theorem normLtAlgebraMap_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {u : PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a)) (h : F) (hh : h ≠ 0) (h0 : ∀ a, subalgebraInProof c a → primrecSucc (u a h) = 0) :
    ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ,
      (∀ a ρ, IntegralIdentityLogCondition c a ρ → v a ρ (h / (algebraMap _ F κ * z ^ k) - 1) < 1) ∧
      ∀ a, subalgebraInProof c a → ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
        u a (h / (algebraMap _ F κ * z ^ k) - 1 - algebraMap _ F t) < 1 := by
  have v1 : ∀ (w : Valuation F Γ) (x : F), w (x - 1) < 1 → w x = 1 := by
    intro w x hx
    have := w.map_add_eq_of_lt_left (x := 1) (y := x - 1) (by rwa [w.map_one])
    rwa [add_sub_cancel, w.map_one] at this
  have hι : ∀ t : PadicAlgCl p, t ≠ 0 → algebraMap _ F t ≠ 0 := fun t ht =>
    (_root_.map_ne_zero _).mpr ht
  have submoduleInProof_54 : ∀ b, subalgebraInProof c b → ∀ t : PadicAlgCl p, t ≠ 0 → u b (algebraMap _ F t) = 1 := fun b hb t ht =>
    oneIdentity_341 ((Valuation.ne_zero_iff _).mpr (hι t ht)) ((hu b hb).1.1 _) ((hu b hb).1.2 t)
  have valuationEqOne_12 : ∀ b, subalgebraInProof c b → b ≠ 0 → u b z = 1 := by
    intro b hb hb0Impl
    have hNeInProof : u b (z - algebraMap _ F b) ≠ 0 := by
      intro h1
      have := (hu b hb).2.1
      rw [h1] at this
      simp [primrecSucc] at this
    have hlt := oneStrictBound_94 hNeInProof ((hu b hb).1.1 _) (by rw [(hu b hb).2.1]; exact one_pos)
    rw [← submoduleInProof_54 b hb b hb0Impl] at hlt
    have := (u b).map_add_eq_of_lt_left (x := algebraMap _ F b) (y := z - algebraMap _ F b) hlt
    rwa [add_sub_cancel, submoduleInProof_54 b hb b hb0Impl] at this
  have hzρ : ∀ ρ, IntegralIdentityLogCondition c 0 ρ → v 0 ρ z = v 0 ρ (algebraMap _ F ρ) := by
    intro ρ hρ
    have := (hvImpl 0 ρ hρ).2.2.1 X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_one, map_zero,
      sub_zero, Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hι ρ hρ.2.1))]
      at this
    exact this
  have hz : z ≠ 0 := by
    obtain ⟨ackBound_4, kInProof⟩ := existsFlatVleft (p := p) hE.thin
    intro hz0Impl
    have := hzρ ackBound_4 kInProof
    rw [hz0Impl, map_zero] at this
    exact (Valuation.ne_zero_iff _).mpr (hι ackBound_4 kInProof.2.1) this.symm
  obtain ⟨ackBound_4, kInProof⟩ := existsFlatVleft (p := p) hE.thin
  obtain ⟨κ, hκ, k, hk⟩ := algebraMapDistinct_16 hE hvImpl hu h hh kInProof (fun b hb _ => h0 b hb)
  have hallImpl : ∀ ρ, IntegralIdentityLogCondition c 0 ρ → v 0 ρ (h / (algebraMap _ F κ * z ^ k) - 1) < 1 :=
    fun ρ hρ => algebraMapLtOne_7 hE hvImpl hu h hh kInProof hρ (fun b hb _ _ => h0 b hb) hk
  have hk0Impl : c = 0 → k = 0 := by
    intro hc
    have hLogEqAddNonneg : subalgebraInProof c 0 := ⟨by simp, Or.inl hc⟩
    obtain ⟨κ', hκ', r, hr, hg, -⟩ := normLtAlgebraMap hE hvImpl hu hLogEqAddNonneg h hh
    rw [h0 0 hLogEqAddNonneg, zpow_zero, mul_one] at hg
    have key : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < min r 1 → ‖κ'‖ = ‖κ‖ * ‖ρ‖ ^ k := by
      intro ρ kInProof hρr
      have hA : IntegralIdentityLogCondition c 0 ρ := ⟨Or.inr rfl, kInProof, lt_of_lt_of_le hρr (min_le_right _ _),
        by simp [hc, norm_pos_iff.mpr kInProof]⟩
      have e1 := v1 _ _ (hg ρ hA (lt_of_lt_of_le hρr (min_le_left _ _)))
      have e2 := v1 _ _ (hallImpl ρ hA)
      rw [Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hι κ' hκ'))] at e1
      rw [Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr
        (mul_ne_zero (hι κ hκ) (zpow_ne_zero _ hz)))] at e2
      rw [e1, map_mul, map_zpow₀, hzρ ρ hA, ← map_zpow₀, ← map_mul, ← map_zpow₀ (algebraMap _ F),
        ← map_mul] at e2
      have e3Impl := congrArg logLeNatAbs e2
      rw [(hvImpl 0 ρ hA).2.1, (hvImpl 0 ρ hA).2.1, norm_mul, norm_zpow] at e3Impl
      exact Real.log_injOn_pos (norm_pos_iff.mpr hκ')
        (mul_pos (norm_pos_iff.mpr hκ) (zpow_pos (norm_pos_iff.mpr kInProof) _)) e3Impl
    obtain ⟨realInProof_37, h1a, h1b⟩ := NormedField.exists_norm_lt (PadicAlgCl p) (lt_min hr one_pos)
    obtain ⟨impCastHomEq, h2aImpl, h2b⟩ := NormedField.exists_norm_lt (PadicAlgCl p) h1a
    have k1Impl := key realInProof_37 (norm_pos_iff.mp h1a) h1b
    have k2Impl := key impCastHomEq (norm_pos_iff.mp h2aImpl) (lt_trans h2b h1b)
    rw [k1Impl] at k2Impl
    have k3 : ‖realInProof_37‖ ^ k = ‖impCastHomEq‖ ^ k := mul_left_cancel₀ (norm_ne_zero_iff.mpr hκ) k2Impl
    by_contra hk1Impl
    exact absurd ((zpow_left_inj₀ h1a.le h2aImpl.le hk1Impl).mp k3) (ne_of_gt h2b)
  have hf : ∀ b, subalgebraInProof c b → u b (h / (algebraMap _ F κ * z ^ k)) = 1 := by
    intro b hb
    have hubImpl : u b h = 1 :=
      oneIdentity_341 ((Valuation.ne_zero_iff _).mpr hh) ((hu b hb).1.1 _) (h0 b hb)
    have hDistLeO : u b z ^ k = 1 := by
      by_cases hb0Impl : b = 0
      · have hc : c = 0 := by
          rcases hb.2 with hc | hc
          · exact hc
          · rw [hb0Impl, norm_zero] at hc
            exact absurd hc (not_lt.mpr (norm_nonneg _))
        rw [hk0Impl hc, zpow_zero]
      · rw [valuationEqOne_12 b hb hb0Impl, one_zpow]
    rw [map_div₀, map_mul, map_zpow₀, hubImpl, submoduleInProof_54 b hb κ hκ, hDistLeO, mul_one, div_one]
  have hdisc : ∀ a ρ, IntegralIdentityLogCondition c a ρ → v a ρ (h / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
    intro a ρ ha
    by_cases completionEqZero : ‖a‖ ≤ ‖ρ‖
    · have hA : IntegralIdentityLogCondition c 0 ρ := ⟨Or.inr rfl, ha.2.1, ha.2.2.1, by
        rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact lt_of_lt_of_le ha.2.2.2 (max_le completionEqZero le_rfl)⟩
      rw [wIdentity_52 hE ha hA rfl (by simpa using completionEqZero) (hvImpl a ρ ha) (hvImpl 0 ρ hA)]
      exact hallImpl ρ hA
    · rw [not_le] at completionEqZero
      have hNeInProof : a ≠ 0 := by
        rintro rfl
        rw [norm_zero] at completionEqZero
        exact absurd completionEqZero (not_lt.mpr (norm_nonneg _))
      have ha0 : subalgebraInProof c a := ha.1.resolve_right hNeInProof
      have hca : ‖c‖ < ‖a‖ := by
        rcases ha0.2 with hc | hc
        · rw [hc, norm_zero]
          exact norm_pos_iff.mpr hNeInProof
        · exact hc
      have hAa : IntegralIdentityLogCondition c a a := ⟨Or.inl ha0, hNeInProof, ha0.1, by rwa [max_self]⟩
      have hA0Impl : IntegralIdentityLogCondition c 0 a := ⟨Or.inr rfl, hNeInProof, ha0.1, by
        rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact hca⟩
      have hmax := padicAlgClLe hE hvImpl hu (h / (algebraMap _ F κ * z ^ k) - 1)
        (fun b hb => le_trans (Valuation.map_sub _ _ _) (by rw [hf b hb, map_one, max_self]))
        hAa ha completionEqZero.le (Or.inr ⟨completionEqZero, le_rfl⟩)
      rw [wIdentity_52 hE hAa hA0Impl rfl (by simp) (hvImpl a a hAa) (hvImpl 0 a hA0Impl)] at hmax
      exact lt_of_le_of_lt hmax (hallImpl a hA0Impl)
  refine ⟨κ, hκ, k, hdisc, ?_⟩
  intro a ha
  have rEqZero : h / (algebraMap _ F κ * z ^ k) ≠ 0 :=
    div_ne_zero hh (mul_ne_zero (hι κ hκ) (zpow_ne_zero _ hz))
  have subgroupZMod_3 : primrecSucc (u a (h / (algebraMap _ F κ * z ^ k))) = 0 := by
    rw [hf a ha]
    exact primrecSuccEqZero_10
  obtain ⟨κ', hκ', r, hr, hgvImpl, hgu⟩ := normLtAlgebraMap hE hvImpl hu ha _ rEqZero
  rw [subgroupZMod_3, zpow_zero, mul_one] at hgvImpl hgu
  obtain ⟨ρ, algebraMapInProof_148, algebraMapInProof_151⟩ := NormedField.exists_norm_lt (PadicAlgCl p) (lt_min hr one_pos)
  have kInProof : ρ ≠ 0 := norm_pos_iff.mp algebraMapInProof_148
  have hA : IntegralIdentityLogCondition c a ρ := ⟨Or.inl ha, kInProof, lt_of_lt_of_le algebraMapInProof_151 (min_le_right _ _), by
    rcases ha.2 with hc | hc
    · rw [hc, norm_zero]
      exact lt_of_lt_of_le algebraMapInProof_148 (le_max_right _ _)
    · exact lt_of_lt_of_le hc (le_max_left _ _)⟩
  have e1 := hgvImpl ρ hA (lt_of_lt_of_le algebraMapInProof_151 (min_le_left _ _))
  have e2 := hdisc a ρ hA
  have hvf := v1 _ _ e2
  have hValueEqZero_54 : v a ρ (algebraMap _ F κ') = 1 := by
    have e3Impl := v1 _ _ e1
    rw [Valuation.map_div, hvf, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hι κ' hκ'))]
      at e3Impl
    exact e3Impl.symm
  have hidImpl : h / (algebraMap _ F κ * z ^ k) - algebraMap _ F κ' =
      algebraMap _ F κ' * (h / (algebraMap _ F κ * z ^ k) / algebraMap _ F κ' - 1) := by
    field_simp [hι κ' hκ']
  refine ⟨κ' - 1, ?_, ?_⟩
  · by_cases ht : κ' - 1 = 0
    · rw [ht, norm_zero]
      exact one_pos
    have hlt : v a ρ (algebraMap _ F (κ' - 1)) < 1 := by
      have e4 : algebraMap _ F (κ' - 1) = (h / (algebraMap _ F κ * z ^ k) - 1) -
          (h / (algebraMap _ F κ * z ^ k) - algebraMap _ F κ') := by
        rw [map_sub, map_one]
        ring
      rw [e4]
      apply Valuation.map_sub_lt _ e2
      rw [hidImpl, map_mul, hValueEqZero_54, one_mul]
      exact e1
    have hn : v a ρ (algebraMap _ F (κ' - 1)) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hι _ ht)
    rw [iffWithZeroNeZeroIffExists hn ((hvImpl a ρ hA).1 _), (hvImpl a ρ hA).2.1] at hlt
    exact (Real.log_neg_iff (norm_pos_iff.mpr ht)).mp hlt
  · have e5 : h / (algebraMap _ F κ * z ^ k) - 1 - algebraMap _ F (κ' - 1) =
        h / (algebraMap _ F κ * z ^ k) - algebraMap _ F κ' := by
      rw [map_sub, map_one]
      ring
    rw [e5, hidImpl, map_mul, submoduleInProof_54 a ha κ' hκ', one_mul]
    exact hgu

theorem multiplicativeIdentity_48 {γ : Γ} (h0 : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
    neg_neg]
  rfl

theorem primrecSuccEqZero_92 : primrecSucc (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]
  simp only [primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  rfl

theorem primrecSuccIdentity_140 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.snd_add]
  ring

theorem primrecSuccIdentity_126 (x : Γ) : primrecSucc x⁻¹ = -primrecSucc x := by
  by_cases hx : x = 0
  · subst hx
    simp [primrecSucc]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, toAdd_inv,
    ofLex_neg, Prod.snd_neg, neg_neg]

theorem primrecSuccIdentity_171 {x : Γ} (hx : x ≠ 0) (n : ℕ) : primrecSucc (x ^ n) = n * primrecSucc x := by
  induction n with
  | zero => simp [primrecSuccEqZero_92]
  | succ n ih =>
    rw [pow_succ, primrecSuccIdentity_140 (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem oneIdentity_363 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : primrecSucc γ = 0) : γ = 1 := by
  rw [multiplicativeIdentity_48 h0, hl, ho, neg_zero]
  rfl

theorem oneStrictBound_93 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : 0 < primrecSucc γ) : γ < 1 := by
  rw [multiplicativeIdentity_48 h0, hl]
  have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h1, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_ofAdd, toAdd_ofAdd,
    Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨rfl, by simp only; omega⟩

theorem algebraMapEqOne_58 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a b : PadicAlgCl p} {u : Valuation F Γ} (hu : PlacePadicAlgClCondition z η b u) (hab : a ≠ b) :
    u (z - algebraMap _ F a) = 1 := by
  have h1 : u (algebraMap _ F (b - a)) = 1 := by
    apply oneIdentity_363
    · exact (Valuation.ne_zero_iff u).mpr ((_root_.map_ne_zero _).mpr (sub_ne_zero.mpr hab.symm))
    · exact hu.1.1 _
    · exact hu.1.2 _
  have h0 : u (z - algebraMap _ F b) ≠ 0 := by
    intro h
    have h2 := hu.2.1
    rw [h] at h2
    simp [primrecSucc] at h2
  have h2 : u (z - algebraMap _ F b) < 1 :=
    oneStrictBound_93 h0 (hu.1.1 _) (by rw [hu.2.1]; norm_num)
  have h3 : z - algebraMap _ F a = algebraMap _ F (b - a) + (z - algebraMap _ F b) := by
    rw [map_sub]
    ring
  rw [h3, Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact h2), h1]

theorem normLtAeval {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {u : PadicAlgCl p → Valuation F Γ}
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → MvPolynomialCardCondition_27 z η a ρ (v a ρ)) (hu : ∀ a, subalgebraInProof c a → PlacePadicAlgClCondition z η a (u a))
    (hfin : ∀ g : F, g ≠ 0 → {a | subalgebraInProof c a ∧ primrecSucc (u a g) ≠ 0}.Finite)
    (hunit : ∀ h : F, h ≠ 0 → (∀ a, subalgebraInProof c a → primrecSucc (u a h) = 0) →
      ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ,
      (∀ a ρ, IntegralIdentityLogCondition c a ρ → v a ρ (h / (algebraMap _ F κ * z ^ k) - 1) < 1) ∧
      ∀ a, subalgebraInProof c a → ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
        u a (h / (algebraMap _ F κ * z ^ k) - 1 - algebraMap _ F t) < 1) :
    ∀ g, g ≠ 0 → ∃ P Q : (PadicAlgCl p)[X],
      (∀ a ρ, IntegralIdentityLogCondition c a ρ → v a ρ (g * aeval z Q / aeval z P - 1) < 1) ∧
      ∀ a, subalgebraInProof c a → ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
        u a (g * aeval z Q / aeval z P - 1 - algebraMap _ F t) < 1 := by
  intro g hg
  have hz : ∀ a : PadicAlgCl p, z - algebraMap _ F a ≠ 0 := fun a h =>
    hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  have hzneImpl : z ≠ 0 := hE.free.ne_zero
  let S := (hfin g hg).toFinset
  let P0 : (PadicAlgCl p)[X] := ∏ a ∈ S, (X - C a) ^ (primrecSucc (u a g)).toNat
  let LatticeSubmoduleCondition : (PadicAlgCl p)[X] := ∏ a ∈ S, (X - C a) ^ (-primrecSucc (u a g)).toNat
  have hP0 : aeval z P0 = ∏ a ∈ S, (z - algebraMap _ F a) ^ (primrecSucc (u a g)).toNat := by
    simp [P0, map_prod]
  have hAevalGtElim : aeval z LatticeSubmoduleCondition = ∏ a ∈ S, (z - algebraMap _ F a) ^ (-primrecSucc (u a g)).toNat := by
    simp [LatticeSubmoduleCondition, map_prod]
  have hAevalDistinct_23 : aeval z P0 ≠ 0 := by
    rw [hP0]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (hz a)
  have hAevalDistinct_27 : aeval z LatticeSubmoduleCondition ≠ 0 := by
    rw [hAevalGtElim]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (hz a)
  have hfac : ∀ b, subalgebraInProof c b → ∀ n : PadicAlgCl p → ℕ, (b ∉ S → n b = 0) →
      u b (∏ a ∈ S, (z - algebraMap _ F a) ^ n a) = u b (z - algebraMap _ F b) ^ n b := by
    intro b hb n hn
    rw [map_prod, Finset.prod_eq_single b]
    · rw [map_pow]
    · intro a _ hab
      rw [map_pow, algebraMapEqOne_58 (hu b hb) hab, one_pow]
    · intro hbSImpl
      rw [hn hbSImpl, pow_zero, map_one]
  set hq := g * aeval z LatticeSubmoduleCondition / aeval z P0 with rangePolynomial_2
  have hq0Impl : hq ≠ 0 := div_ne_zero (mul_ne_zero hg hAevalDistinct_27) hAevalDistinct_23
  have subgroupZMod_3 : ∀ b, subalgebraInProof c b → primrecSucc (u b hq) = 0 := by
    intro b hb
    have hbSImpl : b ∉ S → primrecSucc (u b g) = 0 := fun hbSImpl => by
      by_contra hNeInProof
      exact hbSImpl ((hfin g hg).mem_toFinset.mpr ⟨hb, hNeInProof⟩)
    have hπ : u b (z - algebraMap _ F b) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hz b)
    have primrecSuccPolynomial : primrecSucc (u b (z - algebraMap _ F b)) = 1 := (hu b hb).2.1
    have hg0 : u b g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    rw [rangePolynomial_2, Valuation.map_div, Valuation.map_mul, hP0, hAevalGtElim,
      hfac b hb (fun a => (primrecSucc (u a g)).toNat) (fun h => by simp [hbSImpl h]),
      hfac b hb (fun a => (-primrecSucc (u a g)).toNat) (fun h => by simp [hbSImpl h]), div_eq_mul_inv,
      primrecSuccIdentity_140 (mul_ne_zero hg0 (pow_ne_zero _ hπ)) (inv_ne_zero (pow_ne_zero _ hπ)),
      primrecSuccIdentity_140 hg0 (pow_ne_zero _ hπ), primrecSuccIdentity_126, primrecSuccIdentity_171 hπ,
      primrecSuccIdentity_171 hπ, primrecSuccPolynomial]
    omega
  obtain ⟨κ, hκ, k, h1, h2⟩ := hunit hq hq0Impl subgroupZMod_3
  refine ⟨C κ * X ^ k.toNat * P0, LatticeSubmoduleCondition * X ^ (-k).toNat, ?_⟩
  have hValueNonneg_22 : algebraMap _ F κ ≠ 0 := (_root_.map_ne_zero _).mpr hκ
  have hzkImpl : z ^ k = z ^ k.toNat / z ^ (-k).toNat := by
    have hk : k = (k.toNat : ℤ) - ((-k).toNat : ℤ) := by omega
    conv_lhs => rw [hk]
    rw [zpow_sub₀ hzneImpl, zpow_natCast, zpow_natCast]
  have key : g * aeval z (LatticeSubmoduleCondition * X ^ (-k).toNat) / aeval z (C κ * X ^ k.toNat * P0) =
      hq / (algebraMap _ F κ * z ^ k) := by
    rw [hzkImpl, rangePolynomial_2]
    simp only [map_mul, map_pow, aeval_X, aeval_C]
    field_simp
  rw [key]
  exact ⟨h1, h2⟩

end ackBoundThin

theorem ackBoundThin : DepTauCardDepData := by
  intro p _ F _ _ D z c η Φ hE
  obtain ⟨ackBound_4, kInProof⟩ := ackBoundThin.existsFlatVleft (p := p) hE.thin
  let v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ := fun a ρ =>
    if h : IntegralIdentityLogCondition c a ρ then Classical.choose (ackBoundThin.existsValuation_5 hE h)
    else Classical.choose (ackBoundThin.existsValuation_5 hE kInProof)
  have hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → ackBoundThin.MvPolynomialCardCondition_27 z η a ρ (v a ρ) := fun a ρ h => by
    simp only [v, dif_pos h]
    exact Classical.choose_spec (ackBoundThin.existsValuation_5 hE h)
  have hv0Impl : ∀ a ρ, ¬ IntegralIdentityLogCondition c a ρ → v a ρ = v 0 ackBound_4 := fun a ρ h => by
    simp only [v, dif_neg h, dif_pos kInProof]
  let u : PadicAlgCl p → Valuation F Γ := fun a =>
    if h : subalgebraInProof c a then Classical.choose (ackBoundThin.existsValuation hE h) else v 0 ackBound_4
  have hu : ∀ a, subalgebraInProof c a → ackBoundThin.PlacePadicAlgClCondition z η a (u a) := fun a h => by
    simp only [u, dif_pos h]
    exact Classical.choose_spec (ackBoundThin.existsValuation hE h)
  refine ⟨{
      v := v
      u := u
      thin := hE.thin
      real := ?_
      «norm» := ?_
      algebraicIndependentIdentity := fun a ρ h P => (hvImpl a ρ h).2.2.1 P
      statement_eq_proof_type := fun a ρ b σ ha hb hr hab =>
        ackBoundThin.wIdentity_52 hE ha hb hr hab (hvImpl a ρ ha) (hvImpl b σ hb)
      place := fun a h => ⟨(hu a h).1, (hu a h).2.1⟩
      split := ackBoundThin.normLtAeval hE hvImpl hu (fun g hg => ackBoundThin.subalgebraDistinct_10 hE hu g hg)
        (fun h hh h0 => ackBoundThin.normLtAlgebraMap_3 hE hvImpl hu h hh h0)
      dense := fun a ρ h => ackBoundThin.aevalLtAlgebraMap hE h (hvImpl a ρ h)
      evalBoundInProof := fun a ρ h => ackBoundThin.algebraMapLeMul_3 hE h (hvImpl a ρ h) D }, ?_⟩
  · intro a ρ g
    by_cases h : IntegralIdentityLogCondition c a ρ
    · exact (hvImpl a ρ h).1 g
    · rw [hv0Impl a ρ h]
      exact (hvImpl 0 ackBound_4 kInProof).1 g
  · intro a ρ t
    by_cases h : IntegralIdentityLogCondition c a ρ
    · exact (hvImpl a ρ h).2.1 t
    · rw [hv0Impl a ρ h]
      exact (hvImpl 0 ackBound_4 kInProof).2.1 t
  · exact ⟨fun a ρ h => (hvImpl a ρ h).2.2.2, fun a h => (hu a h).2.2,
      fun a u' t ha hu' h1 ht h2 g => ackBoundThin.iffHKHu hE ha hu' h1 ht h2 (hu a ha) g⟩

end Arithmetic.PadicValuationGraphs
