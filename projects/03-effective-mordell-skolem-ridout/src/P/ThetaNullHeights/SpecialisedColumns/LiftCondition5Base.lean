module
public import P.ThetaNullHeights.SpecialisedColumns.MatrixIdentity
public import P.EffectiveVojtaInequality.HeightBounds.Aeval

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_5

open MvPolynomial Matrix Arithmetic.V.EffectiveForm

abbrev Base (𝒞 : Cone) (τ : Type) : Type := (𝒞.θ ⊕ 𝒞.η) ⊕ (τ × (𝒞.θ ⊕ 𝒞.η))

def baseInProof_12 {𝒞 : Cone} {τ S : Type} (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) : Base 𝒞 τ → S :=
  Sum.elim x fun q => v q.1 q.2

variable {𝒞 : Cone} {g : ℕ} (𝓗 : ConeFintypeDecEqLabelData 𝒞 g) {τ : Type} [DecidableEq τ]

def mvPolynomialBase_2 (a : 𝒞.θ) (t : τ) (e e' : 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  ∑ c, rename Sum.inl (𝓗.R a e e' c) * X (.inr (t, .inl c))

theorem aevalEqConjIdentity {S : Type} [CommRing S] (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) (a : 𝒞.θ)
    (t : τ) (e e' : 𝓗.E) : aeval (baseInProof_12 x v) (mvPolynomialBase_2 𝓗 a t e e') = 𝓗.conjIdentity x a (v t) e e' := by
  simp [mvPolynomialBase_2, ConeFintypeDecEqLabelData.conjIdentity, baseInProof_12, aeval_rename]

variable (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
  (T : τ → 𝒞.θ) (idealInProof_3 : 𝒞.θ → MvPolynomial (Option τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)

def mvPolynomialBase (j : Fin g) (q : τ × 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ := mvPolynomialBase_2 𝓗 a₀ q.1 (E₀ j) q.2

def toAffinePoint_8 (e : 𝓗.E) (j : Fin g) : MvPolynomial (Base 𝒞 τ) ℤ := rename Sum.inl (𝓗.D (Function.update E₀ j e))

def mvPolynomialBase_3 : MvPolynomial (Base 𝒞 τ) ℤ := (matrixInProof_285 (mvPolynomialBase 𝓗 a₀ E₀) col σ).det

def cardMvPolynomial_2 (I : Fin k → 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  (Matrix.of fun a b => Sum.elim (elimMatrix_2 (mvPolynomialBase 𝓗 a₀ E₀) col σ) (fun i => toAffinePoint_8 𝓗 E₀ (I i)) a
    (σ b)).det

abbrev VariantsImpl (𝓗 : ConeFintypeDecEqLabelData 𝒞 g) (k : ℕ) : Type :=
  (Fin (g - k) × Fin g) ⊕ (Fin k → 𝓗.E) ⊕ ((Fin g → 𝓗.E) × 𝒞.Φ) ⊕ 𝒞.θ ⊕ Unit

def variantsMvPolynomial : VariantsImpl 𝓗 k → MvPolynomial (Base 𝒞 τ) ℤ
  | .inl (i, j) => elimMatrix_2 (mvPolynomialBase 𝓗 a₀ E₀) col σ i j
  | .inr (.inl I) => rename Sum.inl (𝓗.D E₀) * cardMvPolynomial_2 𝓗 a₀ E₀ col σ I
  | .inr (.inr (.inl q)) => rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))
  | .inr (.inr (.inr _)) => 1

def variantsMvPolynomial_2 : VariantsImpl 𝓗 k → MvPolynomial (Base 𝒞 τ) ℤ
  | .inl _ => mvPolynomialBase_3 𝓗 a₀ E₀ col σ
  | .inr (.inl _) => mvPolynomialBase_3 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr (.inl c))) => rename (fun o : Option τ => .inl (.inl (o.elim c T))) (pderiv none (idealInProof_3 c))
  | .inr (.inr (.inr (.inr _))) => rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)

def baseVariants {K : Type} [Field K] (w₀ : Base 𝒞 τ → K) : Base 𝒞 τ ⊕ VariantsImpl 𝓗 k → K :=
  Sum.elim w₀ fun j =>
    aeval w₀ (variantsMvPolynomial 𝓗 a₀ E₀ col σ j) / aeval w₀ (variantsMvPolynomial_2 𝓗 a₀ E₀ col σ T idealInProof_3 α f j)

theorem aevalIdentity_379 {K : Type} [CommRing K] (w₀ : Base 𝒞 τ → K) (i : Fin (g - k)) (j : Fin g) :
    aeval w₀ (elimMatrix_2 (mvPolynomialBase 𝓗 a₀ E₀) col σ i j) =
      elimMatrix_2 (fun j q => aeval w₀ (mvPolynomialBase 𝓗 a₀ E₀ j q)) col σ i j := by
  simpa using colIdentity_10 (aeval w₀ : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom (mvPolynomialBase 𝓗 a₀ E₀)
    col σ i j

theorem aevalIdentity_318 {K : Type} [CommRing K] (w₀ : Base 𝒞 τ → K) :
    aeval w₀ (mvPolynomialBase_3 𝓗 a₀ E₀ col σ) = (matrixInProof_285 (fun j q => aeval w₀ (mvPolynomialBase 𝓗 a₀ E₀ j q)) col σ).det := by
  rw [mvPolynomialBase_3]
  simpa using colIdentity_13 (aeval w₀ : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom (mvPolynomialBase 𝓗 a₀ E₀)
    col σ

def encodeBound (E : FieldCharZeroCharZeroQuotData) [DecidableEq E.τ] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (aevalEqPolynomial : E.τ → Derivation ℚ E.K E.K)
    (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → E.τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
    (T : E.τ → 𝒞.θ) (idealInProof_3 : 𝒞.θ → MvPolynomial (Option E.τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)
    (hopen : 𝓗.AevalIsUnitCondition w) (honeImpl : w (.inl a₀) = 1) (transcendentalAlgebraMap_9 : ∀ t, w (.inl (T t)) = E.y t)
    (hSpanGtWithLp : ∀ t t', aevalEqPolynomial t (E.y t') = if t = t' then 1 else 0) (hP : aeval w (𝓗.D E₀) ≠ 0)
    (hμ : aeval (baseInProof_12 w fun t l => aevalEqPolynomial t (w l)) (mvPolynomialBase_3 𝓗 a₀ E₀ col σ) ≠ 0)
    (hkerImpl : ∀ i q, ∑ j, aeval (baseInProof_12 w fun t l => aevalEqPolynomial t (w l)) (elimMatrix_2 (mvPolynomialBase 𝓗 a₀ E₀) col σ i j) *
      aeval (baseInProof_12 w fun t l => aevalEqPolynomial t (w l)) (mvPolynomialBase 𝓗 a₀ E₀ j q) = 0)
    (hunit : aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀) ≠ 0)
    (hPc : ∀ c, aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (idealInProof_3 c) = 0 ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none (idealInProof_3 c)) ≠ 0) :
    ConePointFreePointData 𝓗 σ (baseVariants 𝓗 a₀ E₀ col σ T idealInProof_3 α f (baseInProof_12 w fun t l => aevalEqPolynomial t (w l))) E.τ where
  point l := .inl (.inl l)
  free := T
  tangent t l := .inl (.inr (t, l))
  frame := E₀
  ν i j := .inr (.inl (i, j))
  u I := .inr (.inr (.inl I))
  target q := .inr (.inr (.inr (.inl q)))
  relations G hG := hopen.1 G hG
  units := by
    show ∃ α f, SubringClosureCondition_3 _ (aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀))
    refine ⟨α, f, hunit, Subring.subset_closure ⟨.inr (.inr (.inr (.inr (.inr ())))), ?_⟩⟩
    show aeval (baseInProof_12 w fun s l => aevalEqPolynomial s (w l)) 1 / aeval (baseInProof_12 w fun s l => aevalEqPolynomial s (w l)) (rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)) = _
    rw [map_one, aeval_rename, one_div]
    rfl
  isTangent t := by
    show ∀ G ∈ 𝒞.I, ∑ l, aevalEqPolynomial t (w l) * aeval w (pderiv l G) = 0
    intro G hG
    have h := Arithmetic.V.valuationInProof.FramesImpl.mvPolynomialIdentity_9 (aevalEqPolynomial t) w G
    rw [hopen.1 G hG, map_zero] at h
    rw [h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  simple c := by
    refine ⟨idealInProof_3 c, ?_⟩
    intro z
    have hz : z = fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
      funext o
      cases o with
      | none => rfl
      | some t => exact transcendentalAlgebraMap_9 t
    rw [hz]
    refine ⟨(hPc c).1, ⟨(hPc c).2, Subring.subset_closure ⟨.inr (.inr (.inr (.inr (.inl c)))), ?_⟩⟩, fun t => ?_⟩
    · show aeval (baseInProof_12 w fun s l => aevalEqPolynomial s (w l)) 1 / aeval (baseInProof_12 w fun s l => aevalEqPolynomial s (w l)) (rename (fun o : Option E.τ => .inl (.inl (o.elim c T))) (pderiv none (idealInProof_3 c))) = _
      have hF : ((baseInProof_12 w fun s l => aevalEqPolynomial s (w l)) ∘ fun o : Option E.τ => (.inl (.inl (o.elim c T)) : Base 𝒞 E.τ)) =
          fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
        funext o
        cases o with
        | none => rfl
        | some t => exact transcendentalAlgebraMap_9 t
      rw [map_one, aeval_rename, one_div, hF]
    · show aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none (idealInProof_3 c)) * aevalEqPolynomial t (w (.inl c)) +
        aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv (some t) (idealInProof_3 c)) = 0
      have h := Arithmetic.V.valuationInProof.FramesImpl.mvPolynomialIdentity_9 (aevalEqPolynomial t) (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (idealInProof_3 c)
      rw [(hPc c).1, map_zero, Fintype.sum_option] at h
      simp only [Option.elim_none, Option.elim_some, hSpanGtWithLp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true] at h
      exact h.symm
  kernel := by
    refine ⟨a₀, honeImpl, fun i t e => ?_⟩
    show ∑ j, aeval (baseInProof_12 w fun s l => aevalEqPolynomial s (w l)) (elimMatrix_2 (mvPolynomialBase 𝓗 a₀ E₀) col σ i j) / aeval (baseInProof_12 w fun s l => aevalEqPolynomial s (w l)) (mvPolynomialBase_3 𝓗 a₀ E₀ col σ) *
      𝓗.conjIdentity w a₀ (fun l => aevalEqPolynomial t (w l)) (E₀ j) e = 0
    have pairInProof_27 : ∀ j, 𝓗.conjIdentity w a₀ (fun l => aevalEqPolynomial t (w l)) (E₀ j) e = aeval (baseInProof_12 w fun s l => aevalEqPolynomial s (w l)) (mvPolynomialBase 𝓗 a₀ E₀ j (t, e)) :=
      fun j => (aevalEqConjIdentity 𝓗 w (fun s l => aevalEqPolynomial s (w l)) a₀ t (E₀ j) e).symm
    simp only [pairInProof_27, div_mul_eq_mul_div, ← Finset.sum_div, hkerImpl, zero_div]
  split i i' := by
    show aeval (baseInProof_12 w fun s l => aevalEqPolynomial s (w l)) (elimMatrix_2 (mvPolynomialBase 𝓗 a₀ E₀) col σ i (σ (.inl i'))) /
      aeval (baseInProof_12 w fun s l => aevalEqPolynomial s (w l)) (mvPolynomialBase_3 𝓗 a₀ E₀ col σ) = if i = i' then 1 else 0
    simp only [elimMatrix_2, Equiv.symm_apply_apply, Sum.elim_inl]
    split_ifs with h
    · exact div_self (by simpa [mvPolynomialBase_3] using hμ)
    · simp
  u_eq I := by
    show aeval w (𝓗.D E₀) ^ k * (aeval (baseInProof_12 w fun s l => aevalEqPolynomial s (w l)) (rename Sum.inl (𝓗.D E₀) * cardMvPolynomial_2 𝓗 a₀ E₀ col σ I) /
      aeval (baseInProof_12 w fun s l => aevalEqPolynomial s (w l)) (mvPolynomialBase_3 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k)) =
      aeval w (𝓗.D E₀) * (Matrix.of fun a b => Sum.elim (fun i j => aeval (baseInProof_12 w fun s l => aevalEqPolynomial s (w l))
        (elimMatrix_2 (mvPolynomialBase 𝓗 a₀ E₀) col σ i j) / aeval (baseInProof_12 w fun s l => aevalEqPolynomial s (w l)) (mvPolynomialBase_3 𝓗 a₀ E₀ col σ))
        (fun i j => 𝓗.isOfFinOrderEqValuationIdentity w E₀ (I i) j) a (σ b)).det
    have hMvPolynomialEqZero_2 : aeval (baseInProof_12 w fun s l => aevalEqPolynomial s (w l)) (rename Sum.inl (𝓗.D E₀)) = aeval w (𝓗.D E₀) := by
      rw [aeval_rename]
      rfl
    have hN : aeval (baseInProof_12 w fun s l => aevalEqPolynomial s (w l)) (cardMvPolynomial_2 𝓗 a₀ E₀ col σ I) = (Matrix.of fun a b => Sum.elim
        (fun i j => aeval (baseInProof_12 w fun s l => aevalEqPolynomial s (w l)) (elimMatrix_2 (mvPolynomialBase 𝓗 a₀ E₀) col σ i j))
        (fun i j => 𝓗.isOfFinOrderEqValuationIdentity w E₀ (I i) j) a (σ b)).det := by
      have h := RingHom.map_det (aeval (baseInProof_12 w fun s l => aevalEqPolynomial s (w l)) : MvPolynomial (Base 𝒞 E.τ) ℤ →ₐ[ℤ] E.K).toRingHom
        (Matrix.of fun a b => Sum.elim (elimMatrix_2 (mvPolynomialBase 𝓗 a₀ E₀) col σ)
          (fun i => toAffinePoint_8 𝓗 E₀ (I i)) a (σ b))
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
      rw [cardMvPolynomial_2, h]
      congr 1
      ext a b
      rcases a with i | i
      · simp [RingHom.mapMatrix_apply]
      · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Sum.elim_inr, toAffinePoint_8,
          ConeFintypeDecEqLabelData.isOfFinOrderEqValuationIdentity, RingHom.coe_coe, aeval_rename]
        rfl
    rw [map_mul, map_mul, map_pow, map_pow, hMvPolynomialEqZero_2, hN, ← matrixIdentity_443 σ _ _ hμ]
    field_simp
  target_eq q := by
    show aeval (baseInProof_12 w fun s l => aevalEqPolynomial s (w l)) (rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))) / aeval (baseInProof_12 w fun s l => aevalEqPolynomial s (w l)) 1 = _
    rw [map_one, div_one, aeval_rename]
    rfl

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_5
