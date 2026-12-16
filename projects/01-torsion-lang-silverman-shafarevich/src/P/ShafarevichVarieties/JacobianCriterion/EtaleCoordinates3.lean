import P.ShafarevichVarieties.GoodReductionOfForms.AnalyticOnNhdInvariant

noncomputable section

open MvPolynomial Topology SmoothHypersurfaces
open Filter hiding map

namespace ProjectiveVarieties

abbrev AddSubmonoidSubmoduleCarrier (N : ℕ) (A : Type) [CommRing A] : Type := MvPolynomial (Fin N) A

abbrev singleIdentityLeD (N n a : ℕ) (A : Type) [CommRing A] : Type := Fin N → (Fin a → Fin (n + 1) → Fin N) → AddSubmonoidSubmoduleCarrier N A

section Defs
variable {N n a : ℕ} {A J : Type} [CommRing A]

def inrBound (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) : Ideal (AddSubmonoidSubmoduleCarrier N A) where
  carrier := {f | IsSaturated I f}
  add_mem' := fun {f g} hf hg l => by
    obtain ⟨u, hu⟩ := hf l
    obtain ⟨v, hvImpl⟩ := hg l
    refine ⟨u + v, ?_⟩
    rw [show X l ^ (u + v) * (f + g) = X l ^ v * (X l ^ u * f) + X l ^ u * (X l ^ v * g) by ring]
    exact I.add_mem (I.mul_mem_left _ hu) (I.mul_mem_left _ hvImpl)
  zero_mem' := fun _ => ⟨0, by simp⟩
  smul_mem' := fun c f hf l => by
    obtain ⟨u, hu⟩ := hf l
    refine ⟨u, ?_⟩
    rw [show X l ^ u * c • f = c * (X l ^ u * f) by rw [smul_eq_mul]; ring]
    exact I.mul_mem_left _ hu

def gen (G : J → AddSubmonoidSubmoduleCarrier N A) : Ideal (AddSubmonoidSubmoduleCarrier N A) := Ideal.span (Set.range G)

def toAffinePoint {B : Type} [CommRing B] (φ : A →+* B) (G : J → AddSubmonoidSubmoduleCarrier N A) : J → AddSubmonoidSubmoduleCarrier N B := fun j => map φ (G j)

def subringInProof_3 (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) : Prop :=
  x ≠ 0 ∧ ∀ f ∈ I, eval₂ φ x f = 0

def OrthonormalCondition (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) (w : Fin (n + 1) → Fin N → k) :
    Prop := LinearIndependent k w ∧ (Submodule.span k (Set.range w) : Set (Fin N → k)) = tangent I φ x

def Val (e : ℕ) (γ : singleIdentityLeD N n a A) {k : Type} [CommRing k] (φ : A →+* k) (x : Fin N → k) (w : Fin (n + 1) → Fin N → k)
    (c : k) : Prop := ∀ l S, eval₂ φ x (γ l S) = c * x l ^ e * ∏ t, (Matrix.of fun i j => w i (S t j)).det

def ComplexCarrier (c : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N A) : Prop := ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), subringInProof_3 (gen G) φ x →
  ∃ (ι : Fin c → J) (κ : Fin c → Fin N), eval₂ φ x (adjugateEqPerm G ι κ) ≠ 0

def SubringGenCondition_2 (c : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N A) : Prop := ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k),
  subringInProof_3 (gen G) φ x → ∃ (ι : Fin c → J) (κ : Fin c → Fin N) (h : AddSubmonoidSubmoduleCarrier N A), (∀ j, h * G j ∈ gen (G ∘ ι)) ∧
    eval₂ φ x (h * adjugateEqPerm G ι κ) ≠ 0

def IndexMatrixCondition (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : A →+* k) (l : Fin N → k),
  (∀ x, subringInProof_3 I φ x → ∑ i, l i * x i = 0) → l = 0

def IsHomogeneousGenCondition (n d a b : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N A) : Prop := (∀ j, (G j).IsHomogeneous d) ∧ SubringGenCondition_2 (N - (n + 1)) G ∧
  ∃ e γ, IsHomogeneousEvalCondition n a b e (gen G) γ

def GenInrBoundCondition (n d a b : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N A) : Prop := IsHomogeneousGenCondition n d a b G ∧ IndexMatrixCondition (gen G) ∧ MvPolynomialIsHomogeneousCondition_13 (inrBound (gen G)) ∧
  ∀ f ∈ inrBound (gen G), f.IsHomogeneous d → f ∈ Submodule.span A (Set.range G)

def detEqUpdate {c : ℕ} (G : Fin c → AddSubmonoidSubmoduleCarrier N A) (κ : Fin c → Fin N) (j : Fin N) (f : AddSubmonoidSubmoduleCarrier N A) : AddSubmonoidSubmoduleCarrier N A :=
  adjugateEqPerm (Fin.cons f G : Fin (c + 1) → AddSubmonoidSubmoduleCarrier N A) id (Fin.cons j κ)

def rel {c : ℕ} (e : ℕ) (γ : singleIdentityLeD N n a A) (G : Fin c → AddSubmonoidSubmoduleCarrier N A) (κ : Fin c → Fin N) (μ : Fin (n + 1) → Fin N)
    (l l' : Fin N) (S S' : Fin a → Fin (n + 1) → Fin N) : AddSubmonoidSubmoduleCarrier N A :=
  X l' ^ e * (∏ t, (Matrix.of fun i j => detEqUpdate G κ (μ i) (X (S' t j))).det) * γ l S -
    X l ^ e * (∏ t, (Matrix.of fun i j => detEqUpdate G κ (μ i) (X (S t j))).det) * γ l' S'

def AbsoluteValueCastCondition (G ξ : J → AddSubmonoidSubmoduleCarrier N A) : Prop := ∃ (e : ℕ) (g : Fin N → Fin N → AddSubmonoidSubmoduleCarrier N A), (∀ i l, (g i l).IsHomogeneous (e + 1)) ∧
  (∀ i l l', IsSaturated (gen G) (X l' ^ e * g i l - X l ^ e * g i l')) ∧
    ∀ j l, IsSaturated (gen G) (∑ i, pderiv i (G j) * g i l - X l ^ e * ξ j)

def ProjectiveVarietiesCondition_14 (A : Type) [CommRing A] (P : ∀ (L : Type) [Field L], (A →+* L) → Prop) : Prop :=
  ∃ u : A, u ≠ 0 ∧ ∀ (L : Type) [Field L] (φ : A →+* L), φ u ≠ 0 → P L φ

def finrankRestrictScalars {L : Type} [Field L] (I : Ideal (AddSubmonoidSubmoduleCarrier N L)) (k : ℕ) : ℕ :=
  Module.finrank L ↥(I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k)

end Defs

def IdealInrBoundCondition : Prop := ∀ (N : ℕ) (A : Type) [CommRing A] (I : Ideal (AddSubmonoidSubmoduleCarrier N A)), I ≤ inrBound I ∧ inrBound (inrBound I) = inrBound I ∧
  (∀ I', I ≤ I' → inrBound I ≤ inrBound I') ∧
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (subringInProof_3 (inrBound I) φ x ↔ subringInProof_3 I φ x) ∧ (subringInProof_3 I φ x → tangent (inrBound I) φ x = tangent I φ x)) ∧
  (∀ f, (∀ (k : Type) [Field k] (φ : A →+* k) x, subringInProof_3 I φ x → eval₂ φ x f = 0) → ∀ l, ∃ e : ℕ, (X l * f) ^ e ∈ I) ∧
  (∀ n a b e γ, IsHomogeneousEvalCondition n a b e (inrBound I) γ ↔ IsHomogeneousEvalCondition n a b e I γ) ∧
  (∀ (B : Type) [CommRing B] (ψ : A →+* B), (inrBound I).map (map ψ) ≤ inrBound (I.map (map ψ)) ∧
    (∀ (k : Type) [Field k] (φ : B →+* k) x, (subringInProof_3 (I.map (map ψ)) φ x ↔ subringInProof_3 I (φ.comp ψ) x) ∧
      (subringInProof_3 I (φ.comp ψ) x → tangent (I.map (map ψ)) φ x = tangent I (φ.comp ψ) x)) ∧
    (∀ n a b e γ, IsHomogeneousEvalCondition n a b e I γ → IsHomogeneousEvalCondition n a b e (I.map (map ψ)) fun l S => map ψ (γ l S)) ∧
    (IndexMatrixCondition I → IndexMatrixCondition (I.map (map ψ))) ∧ ∀ n d a b, IdealMvPolynomialCutMoveData n d a b I → IdealMvPolynomialCutMoveData n d a b (inrBound (I.map (map ψ))))

def SubringGenCondition : Prop := ∀ (N : ℕ) (A J : Type) [CommRing A] [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N A),
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (subringInProof_3 (gen G) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ φ x (G j) = 0) ∧ (subringInProof_3 (gen G) φ x →
    (∀ w, w ∈ tangent (gen G) φ x ↔ ∀ j, ∑ i, eval₂ φ x (pderiv i (G j)) * w i = 0) ∧
    ∀ (n : ℕ) (w : Fin (n + 1) → Fin N → k), OrthonormalCondition (gen G) φ x w → n + 1 ≤ N ∧
      (∃ (ι : Fin (N - (n + 1)) → J) (κ : _), eval₂ φ x (adjugateEqPerm G ι κ) ≠ 0) ∧
      ∀ (ι : Fin (N - (n + 1) + 1) → J) (κ : _), eval₂ φ x (adjugateEqPerm G ι κ) = 0)) ∧
  (∀ d : J → ℕ, (∀ j, (G j).IsHomogeneous (d j)) → (∀ f ∈ gen G, ∀ k, homogeneousComponent k f ∈ gen G) ∧
    (∀ f ∈ inrBound (gen G), ∀ k, homogeneousComponent k f ∈ inrBound (gen G)) ∧ ∀ f ∈ gen G, ∀ k, f.IsHomogeneous k →
      ∃ q : J → AddSubmonoidSubmoduleCarrier N A, (∀ j, (q j).IsHomogeneous (k - d j) ∧ (k < d j → q j = 0)) ∧ f = ∑ j, q j * G j) ∧
  (∀ d c, (∀ j, (G j).IsHomogeneous d) → ∀ (ι : Fin c → J) κ, (adjugateEqPerm G ι κ).IsHomogeneous (c * (d - 1))) ∧
  ∀ (B : Type) [CommRing B] (ψ : A →+* B), gen (toAffinePoint ψ G) = (gen G).map (map ψ) ∧
    (∀ c (ι : Fin c → J) κ, adjugateEqPerm (toAffinePoint ψ G) ι κ = map ψ (adjugateEqPerm G ι κ)) ∧
    (∀ c, (ComplexCarrier c G → ComplexCarrier c (toAffinePoint ψ G)) ∧ (SubringGenCondition_2 c G → SubringGenCondition_2 c (toAffinePoint ψ G))) ∧
    ∀ n d a b, IsHomogeneousGenCondition n d a b G → IsHomogeneousGenCondition n d a b (toAffinePoint ψ G)

def IdealAlgebraMapCondition : Prop := ∀ (N : ℕ) (K L : Type) [Field K] [Field L] [Algebra K L] (I : Ideal (AddSubmonoidSubmoduleCarrier N K)),
  (I.map (map (algebraMap K L))).comap (map (algebraMap K L)) = I ∧
  inrBound (I.map (map (algebraMap K L))) = (inrBound I).map (map (algebraMap K L)) ∧
  ∀ (ι κ : Type) [Fintype ι] (M : κ → ι → AddSubmonoidSubmoduleCarrier N K) (g : ι → AddSubmonoidSubmoduleCarrier N L) (π : L →ₗ[K] K),
    (∀ j, ∑ i, map (algebraMap K L) (M j i) * g i ∈ I.map (map (algebraMap K L))) →
      ∃ g' : ι → AddSubmonoidSubmoduleCarrier N K, (∀ i α, (g' i).coeff α = π ((g i).coeff α)) ∧ ∀ j, ∑ i, M j i * g' i ∈ I

def IdealMoveCondition : Prop := ∀ (N : ℕ) (A : Type) [CommRing A] (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) (g : GL (Fin N) A), move 1 I = I ∧
  (∀ f, subst g.val f ∈ move g I ↔ f ∈ I) ∧ (∀ h, move h (move g I) = move (g * h) I) ∧
  inrBound (move g I) = move g (inrBound I) ∧ (∀ (J : Type) (G : J → AddSubmonoidSubmoduleCarrier N A), gen (fun j => subst g.val (G j)) = move g (gen G)) ∧
  (∀ (B : Type) [CommRing B] (ψ : A →+* B), (move g I).map (map ψ) = move (Matrix.GeneralLinearGroup.map ψ g) (I.map (map ψ))) ∧
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (subringInProof_3 (move g I) φ x ↔ subringInProof_3 I φ ((g.val.map φ).mulVec x)) ∧
    ∀ w, w ∈ tangent (move g I) φ x ↔ (g.val.map φ).mulVec w ∈ tangent I φ ((g.val.map φ).mulVec x)) ∧
  (IndexMatrixCondition I → IndexMatrixCondition (move g I)) ∧ (inrBound I = I → MvPolynomialIsHomogeneousCondition_13 I → MvPolynomialIsHomogeneousCondition_13 (move g I))

def IdealMoveCondition_2 : Prop := ∀ (N n a b : ℕ) (A : Type) [CommRing A] (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) (g : GL (Fin N) A),
  (∀ e γ, IsHomogeneousEvalCondition n a b e I γ → ∃ e' γ', IsHomogeneousEvalCondition n a b e' (move g I) γ' ∧
    ∀ (k : Type) [Field k] (φ : A →+* k) x (w : Fin (n + 1) → Fin N → k) c,
      Val e γ φ ((g.val.map φ).mulVec x) (fun i => (g.val.map φ).mulVec (w i)) c → Val e' γ' φ x w c) ∧
  ∀ d, IdealMvPolynomialCutMoveData n d a b I → IdealMvPolynomialCutMoveData n d a b (move g I)

def GenMoveCondition : Prop := ∀ (N c : ℕ) (A J J' : Type) [CommRing A] [Fintype J] [Fintype J'] (G : J → AddSubmonoidSubmoduleCarrier N A)
  (G' : J' → AddSubmonoidSubmoduleCarrier N A) (g : GL (Fin N) A), gen G' = move g (gen G) →
    (ComplexCarrier c G → ComplexCarrier c G') ∧ (SubringGenCondition_2 c G → SubringGenCondition_2 c G')

def MatrixMvPolynomialCondition_2 : Prop := ∀ (N c : ℕ) (A : Type) [CommRing A] (G : Fin c → AddSubmonoidSubmoduleCarrier N A) (κ : Fin c → Fin N) (j : Fin N),
  (∀ f, detEqUpdate G κ j f = ∑ i, pderiv i f * detEqUpdate G κ j (X i)) ∧ (∀ i, detEqUpdate G κ j (G i) = 0) ∧
  (∀ i, i ∉ Set.range κ → detEqUpdate G κ j (X i) = if i = j then adjugateEqPerm G id κ else 0) ∧
  (∀ d, (∀ i, (G i).IsHomogeneous d) → ∀ i, (detEqUpdate G κ j (X i)).IsHomogeneous (c * (d - 1))) ∧
  ∀ (B : Type) [CommRing B] (ψ : A →+* B) f, detEqUpdate (toAffinePoint ψ G) κ j (map ψ f) = map ψ (detEqUpdate G κ j f)

def ExpSymSubmoduleValuationSubringData : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → AddSubmonoidSubmoduleCarrier N k) (κ : Fin c → Fin N) (x : Fin N → k),
  (∀ i, eval x (G i) = 0) → eval x (adjugateEqPerm G id κ) ≠ 0 →
  (∀ (f : AddSubmonoidSubmoduleCarrier N k) (r : ℕ), ∃ q : AddSubmonoidSubmoduleCarrier N k, (∀ α ∈ q.support, α.degree < r ∧ ∀ i, α (κ i) = 0) ∧
    f - aeval (fun i => X i - C (x i)) q ∈ gen G ⊔ RingHom.ker (eval x) ^ r) ∧
  ∀ (I : Ideal (AddSubmonoidSubmoduleCarrier N k)) f, (∀ r : ℕ, f ∈ I ⊔ RingHom.ker (eval x) ^ r) → ∃ h, eval x h ≠ 0 ∧ h * f ∈ I

def EvalIdealCondition : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → AddSubmonoidSubmoduleCarrier N k) (κ : Fin c → Fin N) (x : Fin N → k),
  (∀ i, eval x (G i) = 0) → eval x (adjugateEqPerm G id κ) ≠ 0 →
    ∃ P : Ideal (AddSubmonoidSubmoduleCarrier N k), P.IsPrime ∧ ∀ f, f ∈ P ↔ ∃ h, eval x h ≠ 0 ∧ h * f ∈ gen G

def IsAlgClosedSubringCondition : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N k), SubringGenCondition_2 c G → ∀ f,
  (∀ (K : Type) [Field K] [IsAlgClosed K] (φ : k →+* K), (∀ x, subringInProof_3 (gen G) φ x → eval₂ φ x f = 0) → IsSaturated (gen G) f)

def GeneratesInProof : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [CharZero k] [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N k), ComplexCarrier c G →
  (∀ (ι : Fin (c + 1) → J) κ, IsSaturated (gen G) (adjugateEqPerm G ι κ)) → SubringGenCondition_2 c G

def IsHomogeneousGenCondition_3 : Prop := ∀ (N n a b e : ℕ) (A J : Type) [CommRing A] [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N A) (γ : singleIdentityLeD N n a A),
  SubringGenCondition_2 (N - (n + 1)) G → n + 1 ≤ N → (∀ l S, (γ l S).IsHomogeneous (e + a * (n + 1) + b)) →
    (IsHomogeneousEvalCondition n a b e (gen G) γ ↔ ∀ (k : Type) [Field k] (φ : A →+* k) x, subringInProof_3 (gen G) φ x →
      (∃ l S, eval₂ φ x (γ l S) ≠ 0) ∧
        ∀ (ι : Fin (N - (n + 1)) → J) κ μ l l' S S', eval₂ φ x (rel e γ (G ∘ ι) κ μ l l' S S') = 0)

def MvPolynomialCardCondition_17 : Prop := ∀ (N : ℕ) (A J L : Type) [CommRing A] [Fintype J] [Field L] (G : J → AddSubmonoidSubmoduleCarrier N A) (d : J → ℕ)
  (φ : A →+* L), (∀ j, (G j).IsHomogeneous (d j)) → (∀ (k : Type) [Field k] (ψ : L →+* k) x, ¬ subringInProof_3 (gen G) (ψ.comp φ) x) →
    ∃ (u : A) (e : ℕ), φ u ≠ 0 ∧ ∀ l : Fin N, (C u : AddSubmonoidSubmoduleCarrier N A) * (X l : AddSubmonoidSubmoduleCarrier N A) ^ e ∈ gen G

def IsDomainIsHomogeneousCondition : Prop := ∀ (N : ℕ) (A J ι κ : Type) [CommRing A] [IsDomain A] [Fintype J] [Fintype ι] [Fintype κ]
  (G : J → AddSubmonoidSubmoduleCarrier N A) (d : J → ℕ) (M : κ → ι → AddSubmonoidSubmoduleCarrier N A) (r : ι → ℕ), (∀ j, (G j).IsHomogeneous (d j)) →
  ∃ (q : ℕ) (z : Fin q → ι → AddSubmonoidSubmoduleCarrier N A), (∀ t, (∀ i, (z t i).IsHomogeneous (r i)) ∧ ∀ j, ∑ i, M j i * z t i ∈ gen G) ∧
    ProjectiveVarietiesCondition_14 A fun L _ φ => ∀ g : ι → AddSubmonoidSubmoduleCarrier N L, (∀ i, (g i).IsHomogeneous (r i)) →
      (∀ j, ∑ i, map φ (M j i) * g i ∈ gen (toAffinePoint φ G)) → ∃ c : Fin q → L, ∀ i, g i = ∑ t, C (c t) * map φ (z t i)

def LeadInlCarrier : Prop := ∀ (N : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [Field E] [Algebra A E] [IsFractionRing A E]
  [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N A) (d : J → ℕ), (∀ j, (G j).IsHomogeneous (d j)) →
    ProjectiveVarietiesCondition_14 A fun _ _ φ => ∀ k, finrankRestrictScalars (gen (toAffinePoint φ G)) k = finrankRestrictScalars (gen (toAffinePoint (algebraMap A E) G)) k

def CharZeroIsHomogeneousCondition : Prop := ∀ (N : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N E) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j)) → ∃ (l : Fin N → ℤ) (e : ℕ), ∀ k ≥ e, ∀ f : AddSubmonoidSubmoduleCarrier N E, f.IsHomogeneous k →
    (∑ i, C (l i : E) * X i) * f ∈ gen G → f ∈ gen G

def IsHomogeneousIsSaturatedCondition {N : ℕ} {L : Type} [Field L] (e₀ : ℕ) (I : Ideal (AddSubmonoidSubmoduleCarrier N L)) : Prop := ∀ k ≥ e₀,
  (∀ f : AddSubmonoidSubmoduleCarrier N L, f.IsHomogeneous k → IsSaturated I f → f ∈ I) ∧ ∀ (e : ℕ) (g : Fin N → AddSubmonoidSubmoduleCarrier N L),
    (∀ l, (g l).IsHomogeneous (e + k)) → (∀ l l', IsSaturated I (X l' ^ e * g l - X l ^ e * g l')) →
      ∃ f : AddSubmonoidSubmoduleCarrier N L, f.IsHomogeneous k ∧ ∀ l, IsSaturated I (g l - X l ^ e * f)

def IdealIsHomogeneousCondition_2 : Prop := ∀ (N e : ℕ) (L : Type) [Field L] (I : Ideal (AddSubmonoidSubmoduleCarrier N L)) (l l' : AddSubmonoidSubmoduleCarrier N L), l.IsHomogeneous 1 →
  l'.IsHomogeneous 1 → (∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) →
  (∀ k ≥ e, ∀ f : AddSubmonoidSubmoduleCarrier N L, f.IsHomogeneous k → (l * f ∈ I → f ∈ I) ∧
    (l' * f ∈ I ⊔ Ideal.span {l} → f ∈ I ⊔ Ideal.span {l})) → IsHomogeneousIsSaturatedCondition e I

def CoeffEvalCondition : Prop := ∀ (N : ℕ) (A J : Type) [CommRing A] [IsDomain A] [CharZero A] [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N A) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j)) → ∃ e₀, ProjectiveVarietiesCondition_14 A fun _ _ φ => IsHomogeneousIsSaturatedCondition e₀ (gen (toAffinePoint φ G))

def IsDomainCharZeroCondition_4 : Prop := ∀ (N n d a b : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N A), (∀ j, (G j).IsHomogeneous d) →
    ProjectiveVarietiesCondition_14 A fun _ _ φ => IsHomogeneousGenCondition n d a b (toAffinePoint φ G) → IsHomogeneousGenCondition n d a b (toAffinePoint (algebraMap A E) G)

def IsDomainCharZeroCondition_3 : Prop := ∀ (N c d : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N A), (∀ j, (G j).IsHomogeneous d) →
    ProjectiveVarietiesCondition_14 A fun _ _ φ => SubringGenCondition_2 c (toAffinePoint φ G) → SubringGenCondition_2 c (toAffinePoint (algebraMap A E) G)

def IsDomainCharZeroCondition_7 : Prop := ∀ (N n d a b : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N A), (∀ j, (G j).IsHomogeneous d) →
    ProjectiveVarietiesCondition_14 A fun _ _ φ => GenInrBoundCondition n d a b (toAffinePoint φ G) → GenInrBoundCondition n d a b (toAffinePoint (algebraMap A E) G)

def SubmoduleSpanCondition_33 : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N K), GenInrBoundCondition n d a b G →
  (∀ (L : Type) [Field L] (φ : K →+* L), GenInrBoundCondition n d a b (toAffinePoint φ G)) ∧ ∀ (G' : J → AddSubmonoidSubmoduleCarrier N K) (g : GL (Fin N) K),
    Submodule.span K (Set.range G') = Submodule.span K (Set.range fun j => subst g.val (G j)) → GenInrBoundCondition n d a b G'

def InjectiveRangeCondition_4 : Prop := ∀ (N n d a b : ℕ) (E J : Type) [Field E] [Fintype J] (G₀ : J → AddSubmonoidSubmoduleCarrier N E), IsHomogeneousGenCondition n d a b G₀ →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → AddSubmonoidSubmoduleCarrier N A), Function.Injective ι →
    T ⊆ Set.range ι → toAffinePoint ι G = G₀ → IsHomogeneousGenCondition n d a b G

def GenInjectiveCondition : Prop := ∀ (N : ℕ) (E J : Type) [Field E] [Fintype J] (G₀ : J → AddSubmonoidSubmoduleCarrier N E), IndexMatrixCondition (gen G₀) →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → AddSubmonoidSubmoduleCarrier N A), Function.Injective ι →
    T ⊆ Set.range ι → toAffinePoint ι G = G₀ → IndexMatrixCondition (gen G)

def TopBotCondition_2 : Prop := ∀ (N d p : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G₀ : J → AddSubmonoidSubmoduleCarrier N E)
  (mvPolynomialInProof_1018 : Fin p → J → AddSubmonoidSubmoduleCarrier N E), (∀ j, (G₀ j).IsHomogeneous d ∧ ∀ i, (mvPolynomialInProof_1018 i j).IsHomogeneous d) →
  (∀ v : Fin p → E, AbsoluteValueCastCondition G₀ (∑ i, v i • mvPolynomialInProof_1018 i) → v = 0) →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → AddSubmonoidSubmoduleCarrier N A) (ξ : Fin p → J → AddSubmonoidSubmoduleCarrier N A),
    Function.Injective ι → T ⊆ Set.range ι → toAffinePoint ι G = G₀ → (∀ i, toAffinePoint ι (ξ i) = mvPolynomialInProof_1018 i) →
      ∀ (L : Type) [Field L] (φ : A →+* L) (v : Fin p → L), AbsoluteValueCastCondition (toAffinePoint φ G) (∑ i, v i • toAffinePoint φ (ξ i)) → v = 0

def CharZeroIdealCondition_8 : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [CharZero K] [Fintype J] (I : Ideal (AddSubmonoidSubmoduleCarrier N K))
  (G : J → AddSubmonoidSubmoduleCarrier N K), IdealMvPolynomialCutMoveData n d a b I → MvPolynomialIsHomogeneousCondition_13 I →
  (∀ f, f ∈ Submodule.span K (Set.range G) ↔ f ∈ I ∧ f.IsHomogeneous d) → GenInrBoundCondition n d a b G ∧ inrBound (gen G) = I

def EtaleCoordinates : Prop := ∀ (N c : ℕ) (G : Fin c → addSubmonoidInProof N) (κ : Fin c → Fin N) (x : Fin N → ℂ), (∀ i, eval x (G i) = 0) →
  eval x (adjugateEqPerm G id κ) ≠ 0 → ∃ σ : (Fin N → ℂ) → Fin N → ℂ, AnalyticAt ℂ σ x ∧ ∀ᶠ y in 𝓝 x,
    (∀ i, eval (σ y) (G i) = 0) ∧ (∀ i, i ∉ Set.range κ → σ y i = y i) ∧ ((∀ i, eval y (G i) = 0) → σ y = y)

def IsIntegralCondition_2 : Prop := ∀ (N c : ℕ) (G : Fin c → addSubmonoidInProof N) (κ : Fin c → Fin N) (x : Fin N → ℂ) (f g : addSubmonoidInProof N)
  (y : (Fin N → ℂ) → ℂ), (∀ i, eval x (G i) = 0) → eval x (adjugateEqPerm G id κ) ≠ 0 → AnalyticAt ℂ y x →
  (∀ᶠ z in 𝓝 x, (∀ i, eval z (G i) = 0) → eval z f = eval z g * y z) →
    ∃ u f' : addSubmonoidInProof N, eval x u ≠ 0 ∧ u * f - f' * g ∈ gen G

def IdealAddSubmonoidCondition : Prop := ∀ (N : ℕ) (P : Ideal (addSubmonoidInProof N)) (u : addSubmonoidInProof N) (y : (Fin N → ℂ) → ℂ) (B : ℝ) (k : ℕ), P.IsPrime →
  u ∉ P → AnalyticAtCondition_14 {x | (∀ f ∈ P, eval x f = 0) ∧ eval x u ≠ 0} y →
  (∀ x, (∀ f ∈ P, eval x f = 0) → eval x u ≠ 0 → ‖y x‖ ≤ B * (1 + ‖x‖) ^ k) →
    ∃ f g : addSubmonoidInProof N, g ∉ P ∧ ∀ x, (∀ f ∈ P, eval x f = 0) → eval x f = eval x g * y x

def AddSubmonoidConeCondition : Prop := ∀ (N c k : ℕ) (J : Type) [Fintype J] (G : J → addSubmonoidInProof N) (y : (Fin N → ℂ) → ℂ) (B : ℝ),
  SubringGenCondition_2 c G → AnalyticAtCondition_14 (coneImpl G) y → (∀ x ∈ coneImpl G, ‖y x‖ ≤ B * (1 + ‖x‖) ^ k) → ∀ x ∈ coneImpl G,
    ∃ u f : addSubmonoidInProof N, eval x u ≠ 0 ∧ ∀ z ∈ coneImpl G, eval z f = eval z u * y z

def AddSubmonoidIsHomogeneousCondition_7 : Prop := ∀ (N c d : ℕ) (J : Type) [Fintype J] (G ξ : J → addSubmonoidInProof N) (Y : Fin N → (Fin N → ℂ) → ℂ),
  (∀ j, (G j).IsHomogeneous d) → SubringGenCondition_2 c G → (∀ i, AnalyticAtCondition_14 (coneImpl G) (Y i)) →
  (∀ x ∈ coneImpl G, (∀ i (t : ℂ), t ≠ 0 → Y i (t • x) = t * Y i x) ∧
    ∀ j, ∑ i, eval x (pderiv i (G j)) * Y i x = eval x (ξ j)) → AbsoluteValueCastCondition G ξ

end ProjectiveVarieties
