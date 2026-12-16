import P.AbcPolynomialMethod.FinalStage.Valuation

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.primeAlgebraicNumbers
open NumberField IsDedekindDomain MapRingEquivApplyMapRingHomApplyTheory

namespace SubLeSubImpliesTrueTheory

section GenLogCondition
variable {L : Type} [Field L] [NumberField L]

def disjointUnionImpl (S : Finset Nat.Primes) (f : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ) (f' : (L ≃ₐ[ℚ] L) → ℝ) : ℝ :=
  ∑ q ∈ S, ∑ h, f q h * Real.log (q : ℕ) + ∑ h, f' h

theorem disjointUnionIdentity_3 (S : Finset Nat.Primes) (f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' g' : (L ≃ₐ[ℚ] L) → ℝ) :
    disjointUnionImpl S (f + g) (f' + g') = disjointUnionImpl S f f' + disjointUnionImpl S g g' := by
  simp only [disjointUnionImpl, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem disjointUnionIdentity_5 (S : Finset Nat.Primes) (f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' g' : (L ≃ₐ[ℚ] L) → ℝ) :
    disjointUnionImpl S (f - g) (f' - g') = disjointUnionImpl S f f' - disjointUnionImpl S g g' := by
  simp only [disjointUnionImpl, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

theorem disjointUnionIdentity (S : Finset Nat.Primes) {ι : Type} (t : Finset ι)
    (f : ι → Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' : ι → (L ≃ₐ[ℚ] L) → ℝ) : disjointUnionImpl S (∑ a ∈ t, f a) (∑ a ∈ t, f' a) = ∑ a ∈ t,
        disjointUnionImpl S (f a) (f' a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [disjointUnionImpl]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
                          disjointUnionIdentity_3, ih]

theorem disjointUnionBound_3 (S : Finset Nat.Primes) {f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ}
    {f' g' : (L ≃ₐ[ℚ] L) → ℝ}
    (hf : ∀ q ∈ S, ∀ h, f q h ≤ g q h) (hf' : ∀ h, f' h ≤ g' h) : disjointUnionImpl S f f' ≤ disjointUnionImpl S g g' :=
  add_le_add (Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_right (hf q hq h) (Real.log_natCast_nonneg _))
        (Finset.sum_le_sum fun h _ => hf' h)

def primesInProof_15 (w : Nat.Primes → SharpInequalityReduction.heightOneSpectrum_3 L) (y : L) : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
  fun q h => SharpInequalityReduction.clsInProof_2 (w q) q (h y)

def primesInProof_13 (w : Nat.Primes → SharpInequalityReduction.heightOneSpectrum_3 L) (y : L) : Nat.Primes → (L ≃ₐ[ℚ] L) →
    ℝ :=
  fun q h => max (SharpInequalityReduction.clsInProof_2 (w q) q (h y)) 0

def logInProof_106 (τ : L →+* ℂ) (y : L) : (L ≃ₐ[ℚ] L) → ℝ := fun h => -Real.log ‖τ (h y)‖

def maxLog_5 (τ : L →+* ℂ) (y : L) : (L ≃ₐ[ℚ] L) → ℝ := fun h => max (-Real.log ‖τ (h y)‖) 0

theorem primesLogEqDisjointUnion (w : Nat.Primes → SharpInequalityReduction.heightOneSpectrum_3 L) (τ : L →+* ℂ) (φ : ℝ → ℝ) (y : L)
    (S : Finset Nat.Primes)
    (hS : ∀ q ∉ S, ∀ h : L ≃ₐ[ℚ] L, φ (SharpInequalityReduction.clsInProof_2 (w q) q (h y)) = 0) :
    SharpInequalityReduction.primesLog_2 w τ φ y * Nat.card (L ≃ₐ[ℚ] L) =
      disjointUnionImpl S (fun q h => φ (SharpInequalityReduction.clsInProof_2 (w q) q (h y)))
          (fun h => φ (-Real.log ‖τ (h y)‖)) := by
  have hG : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≠ 0 := by
    have : 0 < Nat.card (L ≃ₐ[ℚ] L) := Nat.card_pos
    positivity
  unfold SharpInequalityReduction.primesLog_2 disjointUnionImpl
  rw [div_mul_cancel₀ _ hG]
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun q hq => ?_]
  by_contra hqS
  exact hq (by simp [hS q hqS])

end GenLogCondition

section Local
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] {d s : ℕ}

def maxValuation (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (grImpl : Fin d → Fin s → L) (A : Fin s → Fin d)
    (W : SharpInequalityReduction.heightOneSpectrum_3 L) (q : ℕ)
    (P : Fin d → SharpInequalityReduction.heightOneSpectrum_3 F) : ℝ :=
  ∑ a, (SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 W q) (σ (A a) x₀) - valuationInProof_14 W (σ (A a) x₀)
      (SharpInequalityReduction.sInfMatrixGt (P (A a)) (q : F)).toNat) -
    (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + SharpInequalityReduction.clsInProof_2 W q (d.factorial :
        L)) + 1 else 0) -
    SharpInequalityReduction.clsInProof_2 W q (Matrix.of fun a => grImpl (A a)).det

theorem maxLeMaxValuation (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (grImpl : Fin d → Fin s → L) (A : Fin s → Fin d)
    {w : SharpInequalityReduction.heightOneSpectrum_3 L}
    {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q) (h : L ≃ₐ[ℚ] L) (P : Fin d → SharpInequalityReduction.heightOneSpectrum_3 F) :
    ∑ a, (max (SharpInequalityReduction.clsInProof_2 w q (h (σ (A a) x₀))) 0 + SharpInequalityReduction.clsInProof_2 w q (h
        (1 - σ (A a) x₀))) -
        ∑ a, valuationInProof_14 (heightOneSpectrumComap h w) (σ (A a) x₀) (SharpInequalityReduction.sInfMatrixGt (P (A a)) (q : F)).toNat -
        (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + SharpInequalityReduction.clsInProof_2 w q
            (d.factorial : L)) + 1 else 0) -
        SharpInequalityReduction.clsInProof_2 w q (h (Matrix.of fun a => grImpl (A a)).det) ≤
      maxValuation σ x₀ grImpl A (heightOneSpectrumComap h w) q P := by
  have algebraMapInProof_149 : ∀ y : L, max (SharpInequalityReduction.clsInProof_2 w q (h y)) 0 + SharpInequalityReduction.clsInProof_2 w q (h
      (1 - y)) ≤
      SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 (heightOneSpectrumComap h w) q) y := by
    intro y
    have := maxBound_17 (overInProof_5 h hw) y
    rwa [adicAbvEq, adicAbvEq] at this
  have hsum : ∑ a, (max (SharpInequalityReduction.clsInProof_2 w q (h (σ (A a) x₀))) 0 +
      SharpInequalityReduction.clsInProof_2 w q (h (1 - σ (A a) x₀))) -
      ∑ a, valuationInProof_14 (heightOneSpectrumComap h w) (σ (A a) x₀) (SharpInequalityReduction.sInfMatrixGt (P (A a)) (q : F)).toNat ≤
      ∑ a, (SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 (heightOneSpectrumComap h w) q) (σ (A a) x₀) -
        valuationInProof_14 (heightOneSpectrumComap h w) (σ (A a) x₀) (SharpInequalityReduction.sInfMatrixGt (P (A a)) (q : F)).toNat) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun a _ => by linarith [algebraMapInProof_149 (σ (A a) x₀)]
  unfold maxValuation
  simp only [adicAbvEq, map_natCast]
  linarith

def maxLog_6 (x : Fin d → L) (grImpl : Fin d → Fin s → L) (A : Fin s → Fin d) (φ : L →+* ℂ) : ℝ :=
  ∑ a, SharpInequalityReduction.maxInProof_10 (fun y => -Real.log ‖φ y‖) (x (A a)) - s *
    (Real.log 2 - Real.log (d.factorial : ℝ)) + Real.log ‖φ (Matrix.of fun a => grImpl (A a)).det‖

theorem maxLeMaxLog (x : Fin d → L) (grImpl : Fin d → Fin s → L) (A : Fin s → Fin d) (τ : L →+* ℂ)
    (h : L ≃ₐ[ℚ] L) :
    ∑ a, (max (-Real.log ‖τ (h (x (A a)))‖) 0 + -Real.log ‖τ (h (1 - x (A a)))‖) -
        s * (2 * Real.log 2 - Real.log (d.factorial : ℝ)) - -Real.log ‖τ
            (h (Matrix.of fun a => grImpl (A a)).det)‖ ≤
      maxLog_6 x grImpl A (τ.comp (h : L →+* L)) := by
  have algebraMapInProof_149 : ∀ a, max (-Real.log ‖τ (h (x (A a)))‖) 0 + -Real.log ‖τ
      (h (1 - x (A a)))‖ - Real.log 2 ≤ SharpInequalityReduction.maxInProof_10
          (fun y => -Real.log ‖(τ.comp (h : L →+* L)) y‖)
          (x (A a)) :=
    fun a => maxBound_13 (τ.comp (h : L →+* L)) (x (A a))
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => algebraMapInProof_149 a
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
  unfold maxLog_6
  have : ‖(τ.comp (h : L →+* L)) (Matrix.of fun a => grImpl (A a)).det‖ =
      ‖τ (h (Matrix.of fun a => grImpl (A a)).det)‖ := rfl
  rw [this]
  linarith

theorem valuationIdentity_104 (τ : F →ₐ[ℚ] L) {P : SharpInequalityReduction.heightOneSpectrum_3 F} {W : SharpInequalityReduction.heightOneSpectrum_3 L}
    (hP : ∀ y, P.valuation F y < 1 ↔ W.valuation L (τ y) < 1)
    {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) (q : ℕ) :
    valuationInProof_14 W (τ x₀) (SharpInequalityReduction.sInfMatrixGt P (q : F)).toNat =
      if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
          1 then 1 - 1 / (SharpInequalityReduction.sInfMatrixGt P (q : F) : ℝ) else 1 := by
  have e1 := valuationIff_13 hP hx0
  have e2 : P.valuation F (x₀ - 1) = 1 ↔ W.valuation L (1 - τ x₀) = 1 := by
    rw [Valuation.map_sub_swap, ← map_one τ, ← map_sub]
    exact valuationIff_13 hP (sub_ne_zero.2 hx1.symm)
  have hcast : (((SharpInequalityReduction.sInfMatrixGt P (q : F)).toNat : ℕ) : ℝ) = (SharpInequalityReduction.sInfMatrixGt P (q : F)
      : ℝ) := by
    have h0 : ((SharpInequalityReduction.sInfMatrixGt P (q : F)).toNat : ℤ) = SharpInequalityReduction.sInfMatrixGt P (q : F) :=
      Int.toNat_of_nonneg (vAddIffValuation (valuationLeOne_3 P q))
    exact_mod_cast h0
  unfold valuationInProof_14
  rw [hcast]
  by_cases hc : P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) = 1
  · have hc' : W.valuation L (τ x₀) = 1 ∧ W.valuation L (1 - τ x₀) = 1 := ⟨e1.1 hc.1, e2.1 hc.2⟩
    simp only [hc, hc', and_self, ↓reduceIte]
  · have hc' : ¬ (W.valuation L (τ x₀) = 1 ∧ W.valuation L (1 - τ x₀) = 1) :=
      fun h' => hc ⟨e1.2 h'.1, e2.2 h'.2⟩
    simp only [hc, hc', ↓reduceIte]

end Local

theorem logBound_342 (S : Finset Nat.Primes) (G s : ℕ) (o : Nat.Primes → ℝ) (ho : ∀ q, 0 ≤ o q) :
    ∑ q ∈ S, (if (q : ℕ) ≤ G then s * (Real.log 2 + o q) + 1 else 0) * Real.log (q : ℕ) ≤
      s * ∑ q ∈ S, o q * Real.log (q : ℕ) + (s + 1) * (G * (G + 1)) := by
  have hl2Impl : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have htermImpl : ∀ q ∈ S, (if (q : ℕ) ≤ G then s * (Real.log 2 + o q) + 1 else 0) * Real.log (q : ℕ) ≤
      s * (o q * Real.log (q : ℕ)) + (s + 1) * (if (q : ℕ) ≤ G then (G : ℝ) else 0) := by
    intro q _
    have differentiableOnEqExp := Real.log_natCast_nonneg (q : ℕ)
    have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hLogEqMulNonneg_5 : 0 ≤ o q * Real.log (q : ℕ) := mul_nonneg (ho q) differentiableOnEqExp
    split_ifs with hq
    · have hlq : Real.log (q : ℕ) ≤ G := by
        have := Real.log_le_sub_one_of_pos (by exact_mod_cast q.2.pos : (0 : ℝ) < (q : ℕ))
        have : ((q : ℕ) : ℝ) ≤ G := by exact_mod_cast hq
        linarith
      have h1 : Real.log 2 * Real.log (q : ℕ) ≤ G := by nlinarith [Real.log_nonneg one_le_two]
      have h2 : (s : ℝ) * (Real.log 2 * Real.log (q : ℕ)) ≤ s * G :=
          mul_le_mul_of_nonneg_left h1 hsn
      have h3 : (s * (Real.log 2 + o q) + 1) * Real.log (q : ℕ) =
          s * (Real.log 2 * Real.log (q : ℕ)) + s * (o q * Real.log (q : ℕ)) + Real.log
              (q : ℕ) := by ring
      rw [h3]
      linarith
    · nlinarith
  have hcountImpl : ∑ q ∈ S, (if (q : ℕ) ≤ G then (G : ℝ) else 0) ≤ G * (G + 1) := by
    rw [← Finset.sum_filter (p := fun q : Nat.Primes => (q : ℕ) ≤ G), Finset.sum_const,
        nsmul_eq_mul]
    have hc : (S.filter fun q : Nat.Primes => (q : ℕ) ≤ G).card ≤ G + 1 := by
      have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => (q : ℕ) ≤ G)
        (t := Finset.range (G + 1)) (fun q : Nat.Primes => (q : ℕ))
        (fun q hq => by
          rw [Finset.mem_coe, Finset.mem_filter] at hq
          rw [Finset.mem_coe, Finset.mem_range]
          exact Nat.lt_succ_of_le hq.2)
        (fun a _ b _ hab => Subtype.ext hab)
      simpa using this
    have : ((S.filter fun q : Nat.Primes => (q : ℕ) ≤ G).card : ℝ) ≤ G + 1 := by exact_mod_cast hc
    nlinarith [(Nat.cast_nonneg G : (0 : ℝ) ≤ G)]
  calc _ ≤ ∑ q ∈ S, (s * (o q * Real.log (q : ℕ)) + (s + 1) *
        (if (q : ℕ) ≤ G then (G : ℝ) else 0)) :=
        Finset.sum_le_sum htermImpl
    _ = s * ∑ q ∈ S, o q * Real.log (q : ℕ) + (s + 1) * ∑ q ∈ S,
        (if (q : ℕ) ≤ G then (G : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) s]

end SubLeSubImpliesTrueTheory

open SubLeSubImpliesTrueTheory in
theorem finrankPosCard : SharpInequalityReduction.ArithmeticSubmoduleMatrixCondition_15 := by
  intro adicAbvInProof hFI hIP hLogBound_47 locInProof_62 setInProof_2 hPCImpl hComputableGt_2 supportCoeff_37 L F _ _ _ _ _ d s σ x₀ ζ grImpl A hd hgen hdetImpl
  classical
  have hd1Impl : 0 < d := hd ▸ Module.finrank_pos
  have hDLeCard : d ≤ Nat.card (L ≃ₐ[ℚ] L) := hd ▸ finrankLeCard_4 (σ ⟨0, hd1Impl⟩)
  have emptyInProof_10 : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast hd1Impl.trans_le hDLeCard
  have hcard : ((Finset.univ : Finset (L ≃ₐ[ℚ] L)).card : ℝ) = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  have hx0 : x₀ ≠ 0 := fun h => (hgen.ne ⟨0, hd1Impl⟩).1 (by simp [h])
  have hx1 : x₀ ≠ 1 := fun h => (hgen.ne ⟨0, hd1Impl⟩).2 (by simp [h])
  have hfac : ((d.factorial : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have hsub : ∀ i, 1 - σ i x₀ ≠ 0 := fun i => sub_ne_zero.2 (hgen.ne i).2.symm
  choose w₀ hw₀ using fun q : Nat.Primes => existsHeightOneSpectrumAsIdeal (L := L) q.2
  obtain ⟨τ₀⟩ : Nonempty (L →+* ℂ) := inferInstance
  choose P hP using fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) (i : Fin d) =>
    asIdealIdentity ((h : L →ₐ[ℚ] L).comp (σ i)) (hw₀ q)
  have hPc : ∀ q h i y, (P q h i).valuation F y < 1 ↔
      (heightOneSpectrumComap h (w₀ q)).valuation L (σ i y) < 1 := by
    intro q h i y
    rw [hP, valuationIdentity_34]
    rfl
  choose H hHEqSpan boundedDegree_138 using fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
    finitePlaceLeLog adicAbvInProof hFI hIP hLogBound_47 locInProof_62 σ x₀ ζ grImpl A hgen hdetImpl hDLeCard (overInProof_5 h (hw₀ q)) (P q h)
        (hPc q h)
  choose powMemO _ hbest using fun q : Nat.Primes => Finset.exists_max_image Finset.univ
    (fun h => maxValuation σ x₀ grImpl A (heightOneSpectrumComap h (w₀ q)) q (P q h)) Finset.univ_nonempty
  choose SubmoduleIndepCondition primesInProof_31 primesInProof_30 using fun h : L ≃ₐ[ℚ] L =>
    matrixDependentLeLog locInProof_62 ζ (fun i => σ i x₀) grImpl A hgen.ne hdetImpl (τ₀.comp (h : L →+* L))
  obtain ⟨hMap_309, -, hExistsMaxImageUniv⟩ := Finset.exists_max_image Finset.univ
    (fun h : L ≃ₐ[ℚ] L => maxLog_6 (fun i => σ i x₀) grImpl A (τ₀.comp (h : L →+* L)))
        Finset.univ_nonempty
  have hfin : ((⋃ J ∈ {J : Fin s → SharpInequalityReduction.PermEquivPermData d | SharpInequalityReduction.matrixDependent ζ
      (fun i => σ i x₀) grImpl J ≠ 0},
      primesInProof_7 (SharpInequalityReduction.matrixDependent ζ (fun i => σ i x₀) grImpl J)) ∪
      (⋃ b ∈ {b : SharpInequalityReduction.PermEquivPermData d | b.algebraMapIdentity ζ (fun i => σ i x₀) ≠ 0},
      primesInProof_7 (b.algebraMapIdentity ζ (fun i => σ i x₀))) ∪
      (primesInProof_7 (Matrix.of fun a => grImpl (A a)).det ∪ primesInProof_7 ((d.factorial : ℕ) : L)) ∪ ⋃ i,
      (primesInProof_7 (σ i x₀) ∪ primesInProof_7 (1 - σ i x₀))).Finite :=
    (((Set.Finite.biUnion (Set.toFinite _) fun J hJImpl => primesInProof_9 hJImpl).union
      (Set.Finite.biUnion (Set.toFinite _) fun b hb => primesInProof_9 hb)).union
      ((primesInProof_9 hdetImpl).union (primesInProof_9 hfac))).union
      (Set.finite_iUnion fun i => (primesInProof_9 (hgen.ne i).1).union
          (primesInProof_9 (hsub i)))
  set S := hfin.toFinset with hS
  have disjointInProof_22 : ∀ q ∉ S, ∀ J, SharpInequalityReduction.matrixDependent ζ (fun i => σ i x₀) grImpl J ≠ 0 →
      q ∉ primesInProof_7 (SharpInequalityReduction.matrixDependent ζ (fun i => σ i x₀) grImpl J) :=
    fun q hq J hJImpl hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inl (Or.inl (Or.inl (Set.mem_biUnion (x := J) hJImpl hb)))))
  have hSb : ∀ q ∉ S, ∀ b : SharpInequalityReduction.PermEquivPermData d, b.algebraMapIdentity ζ (fun i => σ i x₀) ≠ 0 →
      q ∉ primesInProof_7 (b.algebraMapIdentity ζ (fun i => σ i x₀)) :=
    fun q hq b hb hb' => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inl (Or.inl (Or.inr (Set.mem_biUnion (x := b) hb hb')))))
  have hPrimesIdentity_2 : ∀ q ∉ S, q ∉ primesInProof_7 (Matrix.of fun a => grImpl (A a)).det :=
    fun q hq hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inr (Or.inl hb))))
  have hPrimesIdentity_5 : ∀ q ∉ S, q ∉ primesInProof_7 ((d.factorial : ℕ) : L) :=
    fun q hq hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inr (Or.inr hb))))
  have hSLeStep : ∀ q ∉ S, ∀ i, q ∉ primesInProof_7 (σ i x₀) :=
    fun q hq i hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inl hb⟩)))
  have hPrimesIdentity_4 : ∀ q ∉ S, ∀ i, q ∉ primesInProof_7 (1 - σ i x₀) :=
    fun q hq i hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inr hb⟩)))
  have hzeroImpl : ∀ y : L, (∀ q ∉ S, q ∉ primesInProof_7 y) → ∀ q ∉ S, ∀ h : L ≃ₐ[ℚ] L,
      SharpInequalityReduction.clsInProof_2 (w₀ q) q (h y) = 0 := by
    intro y hy q hq h
    rw [← adicAbvEq]
    exact valueEqZero_161 (overInProof_5 h (hw₀ q)) (hy q hq)
  refine ⟨fun q => heightOneSpectrumComap (powMemO q) (w₀ q), fun q => H q (powMemO q), τ₀.comp (hMap_309 : L →+* L),
    SubmoduleIndepCondition hMap_309, fun q => ⟨overInProof_5 _ (hw₀ q), hHEqSpan q (powMemO q)⟩, (primesInProof_31 hMap_309).1,
    (primesInProof_31 hMap_309).2, ?_⟩
  dsimp only
  have hsupp : Function.support (fun q : Nat.Primes =>
      (-SharpInequalityReduction.clsInProof_2 (heightOneSpectrumComap (powMemO q) (w₀ q)) q (SharpInequalityReduction.matrixDependent ζ
          (fun i => σ i x₀) grImpl (H q (powMemO q))) -
        SharpInequalityReduction.valuationInProof_6 ζ
            (fun i => σ i x₀) (heightOneSpectrumComap (powMemO q) (w₀ q)) (H q (powMemO q))) * Real.log
            (q : ℕ)) ⊆ ↑S := by
    intro q hq
    by_contra hqS
    apply hq
    have hJImpl := (hHEqSpan q (powMemO q)).1
    have hO := overInProof_5 (powMemO q) (hw₀ q)
    have h1 := valueEqZero_161 hO (disjointInProof_22 q hqS _ hJImpl)
    have h2 : SharpInequalityReduction.valuationInProof_6 ζ
        (fun i => σ i x₀) (heightOneSpectrumComap (powMemO q) (w₀ q)) (H q (powMemO q)) = 0 := by
      unfold SharpInequalityReduction.valuationInProof_6
      have hallImpl : ∀ a, (heightOneSpectrumComap (powMemO q) (w₀ q)).valuation L
          ((H q (powMemO q) a).algebraMapIdentity ζ (fun i => σ i x₀)) = 1 :=
        fun a => by
          by_contra hvImpl
          exact hSb q hqS _ (valueNeZero_81 hJImpl a) ⟨_, hO, hvImpl⟩
      simp only [hallImpl, implies_true, ↓reduceIte]
    simp [h1, h2]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hcardImpl : ((Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [Nat.card_eq_fintype_card]
  have step1Impl : disjointUnionImpl S (fun q h => maxValuation σ x₀ grImpl A (heightOneSpectrumComap h (w₀ q)) q (P q h))
      (fun h => maxLog_6 (fun i => σ i x₀) grImpl A (τ₀.comp (h : L →+* L))) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (∑ q ∈ S, (-SharpInequalityReduction.clsInProof_2 (heightOneSpectrumComap (powMemO q) (w₀ q)) q
        (SharpInequalityReduction.matrixDependent ζ (fun i => σ i x₀) grImpl (H q (powMemO q))) -
        SharpInequalityReduction.valuationInProof_6 ζ
            (fun i => σ i x₀) (heightOneSpectrumComap (powMemO q) (w₀ q)) (H q (powMemO q))) * Real.log
        (q : ℕ) + Real.log ‖(τ₀.comp (hMap_309 : L →+* L))
            (SharpInequalityReduction.matrixDependent ζ (fun i => σ i x₀) grImpl (SubmoduleIndepCondition hMap_309))‖) := by
    unfold disjointUnionImpl
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun q _ => ?_) ?_
    · rw [← Finset.sum_mul]
      have h1 : ∑ h, maxValuation σ x₀ grImpl A (heightOneSpectrumComap h (w₀ q)) q (P q h) ≤
          Nat.card (L ≃ₐ[ℚ] L) * maxValuation σ x₀ grImpl A (heightOneSpectrumComap (powMemO q) (w₀ q)) q
              (P q (powMemO q)) := by
        calc _ ≤ ∑ _h : L ≃ₐ[ℚ] L, maxValuation σ x₀ grImpl A (heightOneSpectrumComap (powMemO q) (w₀ q)) q
              (P q (powMemO q)) :=
              Finset.sum_le_sum fun h _ => hbest q h (Finset.mem_univ _)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      have differentiableOnEqExp := Real.log_natCast_nonneg (q : ℕ)
      calc _ ≤ (Nat.card (L ≃ₐ[ℚ] L) * maxValuation σ x₀ grImpl A (heightOneSpectrumComap (powMemO q) (w₀ q)) q
            (P q (powMemO q))) *
            Real.log (q : ℕ) := mul_le_mul_of_nonneg_right h1 differentiableOnEqExp
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (boundedDegree_138 q (powMemO q)) differentiableOnEqExp) emptyInProof_10.le
    · calc _ ≤ ∑ _h : L ≃ₐ[ℚ] L, maxLog_6 (fun i => σ i x₀) grImpl A (τ₀.comp (hMap_309 : L →+* L)) :=
            Finset.sum_le_sum fun h _ => hExistsMaxImageUniv h (Finset.mem_univ _)
        _ = Nat.card (L ≃ₐ[ℚ] L) * maxLog_6 (fun i => σ i x₀) grImpl A
            (τ₀.comp (hMap_309 : L →+* L)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ _ := mul_le_mul_of_nonneg_left (primesInProof_30 hMap_309) emptyInProof_10.le
  have step2Impl : disjointUnionImpl S ((∑ a, (primesInProof_13 w₀ (σ (A a) x₀) + primesInProof_15 w₀ (1 - σ (A a) x₀))) -
      (∑ a, fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
        valuationInProof_14 (heightOneSpectrumComap h (w₀ q)) (σ (A a) x₀) (SharpInequalityReduction.sInfMatrixGt (P q h (A a)) ((q : ℕ) :
            F)).toNat) -
      (fun (q : Nat.Primes) (_ : L ≃ₐ[ℚ] L) => if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then
        s * (Real.log 2 + SharpInequalityReduction.clsInProof_2 (w₀ q) q (d.factorial : L)) + 1 else 0) -
      primesInProof_15 w₀ (Matrix.of fun a => grImpl (A a)).det)
      ((∑ a, (maxLog_5 τ₀ (σ (A a) x₀) + logInProof_106 τ₀ (1 - σ (A a) x₀))) -
      (∑ _a : Fin s, fun _ : L ≃ₐ[ℚ] L => (0 : ℝ)) -
      (fun _ => s * (2 * Real.log 2 - Real.log (d.factorial : ℝ))) - logInProof_106 τ₀
      (Matrix.of fun a => grImpl (A a)).det) ≤
          disjointUnionImpl S (fun q h => maxValuation σ x₀ grImpl A (heightOneSpectrumComap h (w₀ q)) q (P q h))
        (fun h => maxLog_6 (fun i => σ i x₀) grImpl A (τ₀.comp (h : L →+* L))) := by
    refine disjointUnionBound_3 S (fun q _ h => ?_) fun h => ?_
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, primesInProof_13, primesInProof_15]
      exact maxLeMaxValuation σ x₀ grImpl A (hw₀ q) h (P q h)
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, maxLog_5, logInProof_106,
        Finset.sum_const_zero, sub_zero]
      exact maxLeMaxLog (fun i => σ i x₀) grImpl A τ₀ h
  rw [disjointUnionIdentity_5, disjointUnionIdentity_5, disjointUnionIdentity_5, disjointUnionIdentity, disjointUnionIdentity] at step2Impl
  simp only [disjointUnionIdentity_3] at step2Impl
  have hE1 : ∀ a, Nat.card (L ≃ₐ[ℚ] L) * AbcStatement.ht x₀ ≤
      disjointUnionImpl S (primesInProof_13 w₀ (σ (A a) x₀)) (maxLog_5 τ₀ (σ (A a) x₀)) := by
    intro a
    have e := primesLogEqDisjointUnion w₀ τ₀ (fun v => max v 0) (σ (A a) x₀) S
      (fun q hq h => by simp [hzeroImpl _ (fun q hq => hSLeStep q hq (A a)) q hq h])
    calc _ ≤ Nat.card (L ≃ₐ[ℚ] L) * SharpInequalityReduction.primesLog_2 w₀ τ₀ (fun v => max v 0) (σ (A a) x₀) :=
          mul_le_mul_of_nonneg_left (hComputableGt_2 hPCImpl L F (σ (A a)) w₀ τ₀ x₀ hw₀ hx0) emptyInProof_10.le
      _ = _ := by
          rw [mul_comm]
          exact e
  have hE2Impl : ∀ y : L, y ≠ 0 → (∀ q ∉ S, q ∉ primesInProof_7 y) →
      disjointUnionImpl S (primesInProof_15 w₀ y) (logInProof_106 τ₀ y) = 0 := by
    intro y hy hyS
    have e := primesLogEqDisjointUnion w₀ τ₀ id y S (fun q hq h => by simp [hzeroImpl _ hyS q hq h])
    rw [setInProof_2 L w₀ τ₀ y hw₀ hy, zero_mul] at e
    exact e.symm
  have hMap_3 : ∀ a, disjointUnionImpl S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
      valuationInProof_14 (heightOneSpectrumComap h (w₀ q)) (σ (A a) x₀) (SharpInequalityReduction.sInfMatrixGt (P q h (A a)) ((q : ℕ) :
          F)).toNat)
      (fun _ => 0) ≤ Nat.card (L ≃ₐ[ℚ] L) * (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d) := by
    intro a
    have e := supportCoeff_37 hPCImpl L F (σ (A a)) w₀ x₀ (fun q h => P q h (A a)) S hw₀ hx0 hx1
        (fun q h y => hP q h (A a) y)
    rw [div_le_iff₀ emptyInProof_10, hd] at e
    have he : disjointUnionImpl S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
        valuationInProof_14 (heightOneSpectrumComap h (w₀ q)) (σ (A a) x₀) (SharpInequalityReduction.sInfMatrixGt (P q h (A a)) ((q : ℕ) :
            F)).toNat)
        (fun _ => 0) = ∑ q ∈ S, ∑ᶠ h : L ≃ₐ[ℚ] L,
          (if (P q h (A a)).valuation F x₀ = 1 ∧ (P q h (A a)).valuation F (x₀ - 1) =
              1 then 1 - 1 / (SharpInequalityReduction.sInfMatrixGt (P q h (A a)) ((q : ℕ) : F) : ℝ) else 1) *
                  Real.log (q : ℕ) := by
      unfold disjointUnionImpl
      simp only [finsum_eq_sum_of_fintype, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun h _ => ?_
      rw [valuationIdentity_104 (σ (A a)) (hPc q h (A a)) hx0 hx1]
    rw [he, mul_comm]
    exact e
  have hFactorialEqLog : ∑ q ∈ S, SharpInequalityReduction.clsInProof_2 (w₀ q) q (d.factorial : L) * Real.log (q : ℕ) =
      Real.log (d.factorial : ℝ) := by
    have e := hE2Impl _ hfac hPrimesIdentity_5
    unfold disjointUnionImpl primesInProof_15 logInProof_106 at e
    simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hcardImpl] at e
    rw [← Finset.mul_sum] at e
    have e' : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
        (∑ q ∈ S, SharpInequalityReduction.clsInProof_2 (w₀ q) q (d.factorial : L) * Real.log (q : ℕ) - Real.log
            (d.factorial : ℝ)) = 0 := by
      rw [mul_sub]
      linarith
    linarith [(mul_eq_zero.1 e').resolve_left emptyInProof_10.ne']
  have fullCondition : disjointUnionImpl S (fun (q : Nat.Primes) (_ : L ≃ₐ[ℚ] L) => if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then
        s * (Real.log 2 + SharpInequalityReduction.clsInProof_2 (w₀ q) q (d.factorial : L)) + 1 else 0)
      (fun _ => s * (2 * Real.log 2 - Real.log (d.factorial : ℝ))) ≤
      Nat.card (L ≃ₐ[ℚ] L) * ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 *
          s * Real.log 2) := by
    have hc := logBound_342 S (Nat.card (L ≃ₐ[ℚ] L)) s
        (fun q => SharpInequalityReduction.clsInProof_2 (w₀ q) q (d.factorial : L))
      (fun q => valueNonneg_144 (hw₀ q) (valuationLeOne_3 _ _))
    rw [hFactorialEqLog] at hc
    unfold disjointUnionImpl
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardImpl]
    rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ emptyInProof_10.le
    linarith
  have hCardLeSum : (s : ℝ) * (Nat.card (L ≃ₐ[ℚ] L) * AbcStatement.ht x₀) ≤ ∑ a : Fin s,
      (disjointUnionImpl S (primesInProof_13 w₀ (σ (A a) x₀)) (maxLog_5 τ₀ (σ (A a) x₀)) +
        disjointUnionImpl S (primesInProof_15 w₀ (1 - σ (A a) x₀)) (logInProof_106 τ₀ (1 - σ (A a) x₀))) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      (hE1 a).trans_eq (add_zero _).symm |>.trans_eq
          (congrArg _ (hE2Impl _ (hsub (A a)) fun q hq => hPrimesIdentity_4 q hq (A a))).symm
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have hDisjointUnionGt : ∑ a : Fin s, disjointUnionImpl S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
      valuationInProof_14 (heightOneSpectrumComap h (w₀ q)) (σ (A a) x₀) (SharpInequalityReduction.sInfMatrixGt (P q h (A a)) ((q : ℕ) :
          F)).toNat)
      (fun _ => 0) ≤ s * (Nat.card (L ≃ₐ[ℚ] L) *
          (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hMap_3 a
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have hMap_7 := hE2Impl _ hdetImpl hPrimesIdentity_2
  have hmainImpl : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
      (s * (AbcStatement.ht x₀ - (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) - ((s + 1) *
          (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2)) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (∑ q ∈ S, (-SharpInequalityReduction.clsInProof_2 (heightOneSpectrumComap (powMemO q) (w₀ q)) q
        (SharpInequalityReduction.matrixDependent ζ (fun i => σ i x₀) grImpl (H q (powMemO q))) -
        SharpInequalityReduction.valuationInProof_6 ζ
            (fun i => σ i x₀) (heightOneSpectrumComap (powMemO q) (w₀ q)) (H q (powMemO q))) * Real.log
        (q : ℕ) + Real.log ‖(τ₀.comp (hMap_309 : L →+* L))
            (SharpInequalityReduction.matrixDependent ζ (fun i => σ i x₀) grImpl (SubmoduleIndepCondition hMap_309))‖) := by
    have hring : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
        (s * (AbcStatement.ht x₀ - (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) - ((s + 1) *
            (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2)) =
        s * (Nat.card (L ≃ₐ[ℚ] L) * AbcStatement.ht x₀) -
          s * (Nat.card (L ≃ₐ[ℚ] L) * (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) -
          Nat.card (L ≃ₐ[ℚ] L) * ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) +
            2 * s * Real.log 2) := by ring
    rw [hring]
    refine le_trans ?_ (step2Impl.trans step1Impl)
    rw [hMap_7, sub_zero]
    exact sub_le_sub (sub_le_sub hCardLeSum hDisjointUnionGt) fullCondition
  have hfinalImpl := le_of_mul_le_mul_left hmainImpl emptyInProof_10
  have hl2Impl : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hPolynomialDvdG : (0 : ℝ) ≤ Nat.card (L ≃ₐ[ℚ] L) := emptyInProof_10.le
  have hB : (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2 ≤
      4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by
    have g1 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ≤
        (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by
      nlinarith
    have g2 : (1 : ℝ) ≤ (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by nlinarith
    have continuousLinearMapInProof := mul_le_mul_of_nonneg_left g1 (by linarith : (0 : ℝ) ≤ s + 1)
    have subgroupInProof_2 := mul_le_mul_of_nonneg_left g2 (by linarith : (0 : ℝ) ≤ s + 1)
    have decayLog := mul_le_mul_of_nonneg_left hl2Impl hsn
    nlinarith
  have hAbcStatementIdentity_2 : (s : ℝ) * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) =
      s * (AbcStatement.ht x₀ - (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) := by ring
  rw [hAbcStatementIdentity_2]
  linarith

end ExplicitBounds.NumberFieldAbc.primeAlgebraicNumbers
