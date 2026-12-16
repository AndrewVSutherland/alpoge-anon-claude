import P.EffectiveVojtaInequality.TangentFormHeights.OrderOneCentersIsolated

noncomputable section
namespace Arithmetic.TangentFormHeights
open NumberField Height MvPolynomial Module IsWeightedHomogeneousLogHeightTheory

private def split {τ : Type} [DecidableEq τ] (D : Finset τ) : {s // s ∉ D} ⊕ D ≃ τ where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun l := if h : l ∈ D then .inr ⟨l, h⟩ else .inl ⟨l, h⟩
  left_inv := by rintro (⟨l, h⟩ | ⟨l, h⟩) <;> simp [h]
  right_inv l := by by_cases h : l ∈ D <;> simp [h]

private lemma finsuppIdentity_6 {ι ι' M : Type} [AddCommMonoid M] (f : ι → ι') (w : ι' → M) (u : ι →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp [Finsupp.weight_apply, Finsupp.sum_mapDomain_index, add_smul]

private lemma submoduleMatrixRename {ι ι' B : Type} [DecidableEq B] {β : ι → B} {β' : ι' → B} {n : ℕ} {f : ι → ι'}
    (hf : Function.Injective f) (hβ : ∀ l, β' (f l) = β l) {P : MvPolynomial ι ℤ} (hP : MatrixDerivationCondition β n P) :
    MatrixDerivationCondition β' n (rename f P) := by
  classical
  obtain ⟨⟨k, hk⟩, hdegImpl, hc⟩ := hP
  refine ⟨⟨k, fun {d} hd => ?_⟩, ?_, fun α => ?_⟩
  · rw [← MvPolynomial.mem_support_iff, support_rename_of_injective hf, Finset.mem_image] at hd
    obtain ⟨u, hu, rfl⟩ := hd
    rw [finsuppIdentity_6]
    convert hk (MvPolynomial.mem_support_iff.mp hu) using 3
    funext l
    simp [hβ]
  · exact (totalDegree_rename_le f P).trans hdegImpl
  · by_cases hα : α ∈ (rename f P).support
    · rw [support_rename_of_injective hf, Finset.mem_image] at hα
      obtain ⟨u, -, rfl⟩ := hα
      rw [coeff_rename_mapDomain f hf]
      exact hc u
    · rw [MvPolynomial.notMem_support_iff.mp hα]
      simp

section Transport
variable {τ ι F : Type} [Field F]

private lemma aevalIdentity_115 (g : ι ≃ τ) (x : τ → F) (P : MvPolynomial τ ℤ) (l : ι) :
    aeval (x ∘ g) (pderiv l (rename g.symm P)) = aeval x (pderiv (g l) P) := by
  conv_lhs => rw [← g.symm_apply_apply l]
  have hx : (x ∘ g) ∘ g.symm = x := by
    funext t
    simp
  rw [pderiv_rename g.symm.injective, aeval_rename, hx]

private lemma aevalIdentity_651 (g : ι ≃ τ) (x : τ → F) (P : MvPolynomial τ ℤ) :
    aeval (x ∘ g) (rename g.symm P) = aeval x P := by
  have hx : (x ∘ g) ∘ g.symm = x := by
    funext t
    simp
  rw [aeval_rename, hx]

private lemma matrixIdentity_1015 {σ : Type} [Fintype σ] [DecidableEq σ] (g : ι → τ) (Λ : Set τ) (x : τ → F)
    (w : σ → τ → F) (I J : σ → ι) :
    matrixInProof_80 (g ⁻¹' Λ) (x ∘ g) (fun s => w s ∘ g) I J = matrixInProof_80 Λ x w (g ∘ I) (g ∘ J) := rfl

variable [NumberField F]

private lemma logHeightIdentity_29 {B : Type} (g : ι ≃ τ) (β : τ → B) (x : τ → F) (b : B) :
    logHeightInProof (β ∘ g) (x ∘ g) b = logHeightInProof β x b := by
  unfold logHeightInProof
  exact logHeight_comp_equiv (g.subtypeEquiv fun _ => Iff.rfl) (fun l : {l // β l = b} => x l)

private lemma unfoldEqInProof_58 {B : Type} (g : ι ≃ τ) (β : τ → B) (Λ : Set τ) (x : τ → F) :
    finitePlaceLog (β ∘ g) (g ⁻¹' Λ) (x ∘ g) = finitePlaceLog β Λ x := by
  unfold finitePlaceLog
  congr! 3 with w
  constructor
  · rintro ⟨l, hl, l', h1, h2⟩
    exact ⟨g l, hl, g l', h1, h2⟩
  · rintro ⟨l, hl, l', h1, h2⟩
    refine ⟨g.symm l, by simpa using hl, g.symm l', by simpa using h1, by simpa using h2⟩

end Transport

theorem hcardHG : NumberFieldDualCondition := by
  intro rangeMemNonunits 𝒟 e B C hG τ F _ _ _ _ β x n S v Λ hvImpl hp hcard hdegImpl hΛ
  let g := split S.D
  have hG' := hG n {s // s ∉ S.D} S.D Bool (β ∘ g) (fun i => rename g.symm (S.R i.1)) (g ⁻¹' Λ)
    (hp.imp_right fun h => by simp [h]) (by rw [Fintype.card_congr g]; exact hcard)
    (fun i => submoduleMatrixRename g.symm.injective (fun l => by simp) (S.small i.1 i.2)) F (x ∘ g)
    (fun s => v s.1 ∘ g) hdegImpl (fun l hl => hΛ _ hl) (fun i => by rw [aevalIdentity_651]; exact S.zero i.1 i.2)
    (by
      convert S.jacobian using 2
      funext i j
      exact aevalIdentity_115 g x _ _)
    (fun s t => by
      have := (hvImpl s.1 s.2).1 t.1 t.2
      simpa [g, split, Subtype.ext_iff] using this)
    (fun s i => by
      simp only [Function.comp_apply, aevalIdentity_115]
      exact (Equiv.sum_comp g (fun l => v s.1 l * aeval x (pderiv l (S.R i.1)))).trans ((hvImpl s.1 s.2).2 i.1 i.2))
  rcases hG' with ⟨H, hH0, hHs, hAevalIdentity_5⟩ | hle
  · refine Or.inl ⟨rename Subtype.val H, fun h => hH0 (rename_injective _ Subtype.val_injective (by simpa using h)),
      submoduleMatrixRename Subtype.val_injective (fun _ => rfl) hHs, fun l hl => ?_, by rw [aeval_rename]; exact hAevalIdentity_5⟩
    obtain ⟨s, -, rfl⟩ := mem_vars_rename _ _ hl
    exact s.2
  · refine Or.inr ?_
    let E : {p : ({s // s ∉ S.D} → {s // s ∉ S.D} ⊕ S.D) × ({s // s ∉ S.D} → {s // s ∉ S.D} ⊕ S.D) //
        (β ∘ g) ∘ p.1 = (β ∘ g) ∘ .inl ∧ (β ∘ g) ∘ p.2 = (β ∘ g) ∘ .inl} ≃
        {p : ({s // s ∉ S.D} → τ) × ({s // s ∉ S.D} → τ) // β ∘ p.1 = β ∘ Subtype.val ∧ β ∘ p.2 = β ∘ Subtype.val} :=
      ((Equiv.arrowCongr (.refl _) g).prodCongr (Equiv.arrowCongr (.refl _) g)).subtypeEquiv fun _ => Iff.rfl
    have transcendentalAlgebraMap_9 : ∑ s, logHeightInProof (β ∘ g) (x ∘ g) ((β ∘ g) (.inl s)) =
        ∑ s : {s // s ∉ S.D}, logHeightInProof β x (β s.1) :=
      Finset.sum_congr rfl fun s _ => logHeightIdentity_29 g β x _
    have hallImpl : ∑ b, logHeightInProof (β ∘ g) (x ∘ g) b = ∑ b, logHeightInProof β x b :=
      Finset.sum_congr rfl fun b _ => logHeightIdentity_29 g β x b
    rw [transcendentalAlgebraMap_9, hallImpl, unfoldEqInProof_58] at hle
    rw [← logHeight_comp_equiv E]
    exact hle

end Arithmetic.TangentFormHeights
