import P.BombieriLangHeights.HeightTransferSites.HeightTransferCondition
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

noncomputable section

namespace Arithmetic.HeightTransfer

open MvPolynomial NumberField V.EffectiveForm

section
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

theorem boundedDegree (h : g ≤ g') (hP : Bounded g P) : Bounded g' P := (boundedDegree_2 σ σ g g' P P).1 h hP

theorem boundedDegreeMvPolynomial (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) := (boundedDegree_2 σ Unit 1 1 0 0).2.2.1 i

theorem boundedDegreeMvPolynomial_2 : Bounded g (1 : MvPolynomial σ ℤ) := by
  simpa using (boundedDegree_2 σ Unit g 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])

theorem boundedDegree_3 (hP : Bounded g P) (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ Unit g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem boundedDegree_4 (hP : Bounded g P) (k : ℕ) : Bounded (k * g) (P ^ k) :=
  (boundedDegree_2 σ Unit g g P 0).2.2.2.2.2.2.2.1 hP k

theorem boundedDegreeRename {τ : Type} (hP : Bounded g P) (f : σ → τ) : Bounded g (rename f P) :=
  (boundedDegree_2 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem exceptionalInProof {R : Type} [CommRing R] {t : σ → R} (h : g ≤ g') : Exceptional g t → Exceptional g' t :=
  Exists.imp fun _ p => ⟨p.1, boundedDegree h p.2.1, p.2.2⟩

theorem algOfSize {R : Type} [CommRing R] {t : σ → R} {a : R} (h : g ≤ g') : AlgOfSize g t a → AlgOfSize g' t a :=
  exceptionalInProof h

end

variable {M r N g g' : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ}
  {p : Fin N → MvPolynomial (Fin (M + 1)) ℤ}

theorem Data.pow (h : Data g B e p) (j : ℕ) (hg : g ≤ g') (hj : j * g ≤ g') : Data g' B e fun i => p i ^ j :=
  ⟨h.1.trans hg, fun l => ⟨(h.2.1 l).1, boundedDegree hg (h.2.1 l).2⟩, fun i => boundedDegree hj (boundedDegree_4 (h.2.2 i) j)⟩

theorem countNonneg {F : Type} [Field F] [NumberField F] (y : Fin (M + 1) → F) :
    0 ≤ count B e y + Real.log |(discr F : ℝ)| :=
  add_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)

theorem heightIdentity_7 {F : Type} [Field F] [NumberField F] (y : Fin (M + 1) → F) (j : ℕ) :
    Height.logHeight (fun i => aeval y (p i ^ j)) = j * Height.logHeight fun i => aeval y (p i) := by
  rw [← Height.logHeight_pow]
  congr 1
  funext i
  simp

namespace Site

variable (X : Site M)

abbrev indepInProof_4 : FieldCharZeroCharZeroQuotData := ⟨X.K, Fin X.n, X.x ∘ X.T, X.basis.1⟩

theorem dimBound : X.n ≤ M + 1 := by simpa using Fintype.card_le_of_injective _ X.basis.1.injective.of_comp

theorem valueNeZero_181 (i : Fin X.n) : X.x (X.T i) ≠ 0 := X.basis.1.ne_zero i

theorem prodIdentity_39 : X.addLeCard (X.x ∘ X.T) = (∏ i, X.x (X.T i))⁻¹ := by
  rw [addLeCard, ← Finset.prod_inv_distrib, ← Matrix.det_diagonal]
  congr 1
  ext i j
  by_cases h : i = j
  · simp [X.dual, h]
  · simp [X.dual, h, Ne.symm h]

variable {X}

theorem CardNatAbsCondition.mono (h : X.CardNatAbsCondition g) (hg : g ≤ g') : X.CardNatAbsCondition g' := fun b => algOfSize hg (h b)

theorem WittVectorMvPolynomialCondition.pow {m k : ℕ} {f : X.K} (h : X.WittVectorMvPolynomialCondition B m k f) (j : ℕ) :
    X.WittVectorMvPolynomialCondition B (m * j) (k * j) (f ^ j) := fun O b a c d => (h O b a c d).imp fun u hu =>
  ⟨hu.1, by rw [pow_mul, pow_mul, ← mul_pow, ← div_pow]; exact pow_mem hu.2.1 j, hu.2.2⟩

end Site

end Arithmetic.HeightTransfer
