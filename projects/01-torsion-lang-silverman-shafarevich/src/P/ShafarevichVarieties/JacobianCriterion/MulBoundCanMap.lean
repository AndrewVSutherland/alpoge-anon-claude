import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3
import P.ShafarevichVarieties.JacobianCriterion.SkolemAll

set_option autoImplicit false
namespace ProjectiveVarieties
open MvPolynomial SmoothHypersurfaces hPowEqLtOfLtOfLe

theorem hPowEqLtOfLtOfLe.isRelPrimeAlgebraMap (cr : MatrixMvPolynomialCondition_2) {N n a c : ℕ} {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (e : ℕ) (γ : singleIdentityLeD N n a A) (G : Fin c → AddSubmonoidSubmoduleCarrier N A)
    (κ : Fin c → Fin N) (μ : Fin (n + 1) → Fin N) (l l' : Fin N) (S S' : Fin a → Fin (n + 1) → Fin N) :
    map ψ (rel e γ G κ μ l l' S S') = rel e (fun l S => map ψ (γ l S)) (toAffinePoint ψ G) κ μ l l' S S' := by
  have h : ∀ s : Fin (n + 1) → Fin N, map ψ (Matrix.of fun i j => detEqUpdate G κ (μ i) (X (s j))).det =
      (Matrix.of fun i j => detEqUpdate (toAffinePoint ψ G) κ (μ i) (X (s j))).det := fun s => by
    rw [RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    exact ((cr N c A G κ (μ i)).2.2.2.2 B ψ (X (s j))).symm.trans (congrArg _ (map_X ψ (s j)))
  unfold rel
  rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_X, map_X, map_prod, map_prod]
  simp only [h]

theorem mulBoundCanMap : IdealInrBoundCondition → SubringGenCondition → MatrixMvPolynomialCondition_2 → IsHomogeneousGenCondition_3 → InjectiveRangeCondition_4 := by
  intro mulBoundInProof gb cr ci N n d a b E J _ _ G₀ ⟨hom, contDiffAtInProof_2, e, γ₀, can⟩
  have on : ∀ (A J : Type) [CommRing A] [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N A) (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k),
      subringInProof_3 (gen G) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ φ x (G j) = 0 := fun A J _ _ G k _ φ x => ((gb N A J G).1 k φ x).1
  have spanBound : ∀ (J : Type) [Fintype J] (F : J → AddSubmonoidSubmoduleCarrier N E) f, EvalMvPolynomialCondition_4 F f → ∀ l, ∃ e : ℕ, (X l * f) ^ e ∈ Ideal.span (Set.range F) :=
    fun J _ F f h => (mulBoundInProof N E (gen F)).2.2.2.2.1 f fun k _ φ x o => h k φ x ((on E J F k φ x).1 o)
  suffices h : subringInProof_10 E fun A _ ι => ∀ G : J → AddSubmonoidSubmoduleCarrier N A, toAffinePoint ι G = G₀ → SubringGenCondition_2 (N - (n + 1)) G ∧ ∃ e γ, IsHomogeneousEvalCondition n a b e (gen G) γ by
    obtain ⟨T, f, h⟩ := h
    exact ⟨T, f, fun A _ ι G i s q => ⟨fun j => IsHomogeneous.of_map i ((congrFun q j).symm ▸ hom j : (toAffinePoint ι G j).IsHomogeneous d), h A ι i s G q⟩⟩
  by_cases le : n + 1 ≤ N
  swap
  · refine (valuationBound_4 spanBound (F₀ := G₀) (f₀ := 1) fun k _ φ x o => absurd ?_ le).mono fun A _ ι _ h G q => ?_
    · have o' := (on E J G₀ k φ x).2 o
      obtain ⟨w, c, w1Impl, w2Impl, -⟩ := can.2 k φ x o'.1 o'.2
      exact ((((gb N E J G₀).1 k φ x).2 o').2 n w ⟨w1Impl, w2Impl⟩).1
    · have z : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), ¬ subringInProof_3 (gen G) φ x := fun k _ φ x o =>
        one_ne_zero ((eval₂_one φ x).symm.trans (h G 1 (congrFun q) (map_one _) k φ x ((on A J G k φ x).1 o)))
      exact ⟨fun k _ φ x o => absurd o (z k φ x), 0, fun _ _ => 0, fun _ _ => isHomogeneous_zero _ _ _, fun k _ φ x x0 o => absurd ⟨x0, o⟩ (z k φ x)⟩
  have c := (ci N n a b e E J G₀ γ₀ contDiffAtInProof_2 le can.1).1 can
  obtain ⟨m, t, ht⟩ := hPowEqLtOfLtOfLe.fin (F := G₀) (H := fun s : {s : (Fin (N - (n + 1)) → J) × (Fin (N - (n + 1)) → Fin N) × AddSubmonoidSubmoduleCarrier N E //
      ∀ j, s.2.2 * G₀ j ∈ gen (G₀ ∘ s.1)} => s.1.2.2 * adjugateEqPerm G₀ s.1.1 s.1.2.1) fun k _ φ x o => by
    obtain ⟨ι, κ, h, p, q⟩ := contDiffAtInProof_2 k φ x ((on E J G₀ k φ x).2 o)
    exact ⟨⟨(ι, κ, h), p⟩, q⟩
  have a1 := hPowEqLtOfLtOfLe.lift fun i => (t i).1.2.2
  have a2 := hPowEqLtOfLtOfLe.lift (Function.uncurry γ₀)
  have a3 := nz spanBound ht
  have a4Impl := subringInProof_10.all fun i => subringInProof_10.all fun j => cardBound ((t i).2 j)
  have ackBound_2 := nz spanBound (F₀ := G₀) (H₀ := Function.uncurry γ₀) fun k _ φ x o => by
    obtain ⟨l, S, q⟩ := (c k φ x ((on E J G₀ k φ x).2 o)).1
    exact ⟨(l, S), q⟩
  have ackBound_3 := subringInProof_10.all fun ι : Fin (N - (n + 1)) → J => subringInProof_10.all fun κ => subringInProof_10.all fun μ => subringInProof_10.all fun l => subringInProof_10.all fun l' => subringInProof_10.all fun S => subringInProof_10.all fun S' =>
    valuationBound_4 spanBound (F₀ := G₀) (f₀ := rel e γ₀ (G₀ ∘ ι) κ μ l l' S S') fun k _ φ x o => (c k φ x ((on E J G₀ k φ x).2 o)).2 ι κ μ l l' S S'
  refine (a1.depGt (a2.depGt (a3.depGt (a4Impl.depGt (ackBound_2.depGt ackBound_3))))).mono ?_
  rintro A _ ι inj ⟨⟨h, b1Impl⟩, ⟨γ, b2Impl⟩, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof⟩ G rfl
  obtain rfl : (fun l S => map ι (γ (l, S))) = γ₀ := funext fun l => funext fun S => b2Impl (l, S)
  have s : SubringGenCondition_2 (N - (n + 1)) G := fun k _ φ x o => by
    obtain ⟨i, q⟩ := b3Impl G (fun i => h i * adjugateEqPerm G (t i).1.1 (t i).1.2.1) (fun _ => rfl)
      (fun i => (map_mul _ _ _).trans (congrArg₂ (· * ·) (b1Impl i) (((gb N A J G).2.2.2 E ι).2.1 _ _ _).symm)) k φ x ((on A J G k φ x).1 o)
    exact ⟨_, _, h i, fun j => b4Impl i j (G ∘ (t i).1.1) _ (fun _ => rfl) ((map_mul _ _ _).trans (congrArg (· * map ι (G j)) (b1Impl i))), q⟩
  refine ⟨s, e, fun l S => γ (l, S), (ci N n a b e A J G _ s le fun l S => IsHomogeneous.of_map inj (can.1 l S)).2 fun k _ φ x o => ⟨?_,
    fun ι' κ μ l l' S S' => phiInProof ι' κ μ l l' S S' G _ (fun _ => rfl) (hPowEqLtOfLtOfLe.isRelPrimeAlgebraMap cr ι e _ _ κ μ l l' S S') k φ x ((on A J G k φ x).1 o)⟩⟩
  obtain ⟨i, q⟩ := pointSubmoduleLePow G γ (fun _ => rfl) b2Impl k φ x ((on A J G k φ x).1 o)
  exact ⟨i.1, i.2, q⟩

end ProjectiveVarieties
