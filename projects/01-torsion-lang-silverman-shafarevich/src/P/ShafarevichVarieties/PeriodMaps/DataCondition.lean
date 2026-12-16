import P.ShafarevichVarieties.PeriodMaps.AnalyticAtEuclideanSpace
import P.ShafarevichVarieties.LocalTrivialisations.TopEqAlg
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge
theorem CardCondition_7.matrixIdentity_5 {A : Type} [AddCommGroup A] [Module ℂ A] {k : ℕ} (θ : A →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ)
    (ι : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] ProjectiveVarietiesCarrier) (x : Fin k → ℂ) (j : ℕ) : ∃ ϑ : MultilinearMap ℂ (fun _ : Fin j => A) ProjectiveVarietiesCarrier,
      ∀ ξ, ϑ ξ = ι (ev ((List.ofFn fun i => θ (ξ i)).prod *ᵥ x)) :=
  ⟨(ι.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin k → ℂ)).symm.toLinearMap ∘ₗ
    (Matrix.toLin' (R := ℂ)).toLinearMap.flip x).compMultilinearMap
      ((MultilinearMap.mkPiAlgebraFin ℂ j _).compLinearMap fun _ => θ), fun _ => rfl⟩

theorem CardCondition_7.idealInclusion {n r j : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : NormedAddCommGroupNormedSpaceCond n V} {Z : submonoidInProof_2 n} (K : ModelInProof G Z)
    (b : Fin r → Completion K.S) (μ : Fin j → Z.M → E n →L[ℝ] E n) (Ω : Z.M → ℂ) {f : Fin j → Matrix (Fin r) (Fin r) ℂ}
    (h : ∀ i, f i = matrixInProof_100 b (K.flipCondition (μ i))) : (List.ofFn f).prod *ᵥ co b (K.top Ω) = K.idealInclusion b (List.ofFn μ) Ω := by
  rw [ModelInProof.idealInclusion, List.map_ofFn, funext h]
  rfl

theorem dataCondition_3 : DepConditionSourceData → ConeTangentCondition → DetEtaleCoordinatesCondition → DataCondition_3 := by
  intro o t1 prodEqMul σ J J'
  have om := o.IdealMvPolynomialCondition_5
  have arrGt := o.OfFunCondition
  have polynomialMvPolynomial_3 := o.submoduleZMod_5
  obtain ⟨m, ⟨Γ⟩⟩ := o.submonoidInProof (σ.r * σ.n)
  have h1 : ∀ G : J' → addSubmonoidInProof σ.N', ∃ (Z : submonoidInProof_2 (σ.r * σ.n)) (ε : Z.M → FlipCondition σ.N'),
      (∃ (Z' : submonoidInProof_2 (σ.r * σ.n)) (ε' : Z'.M → FlipCondition σ.N'), AddSubmonoidFormIsHomogeneousData σ.d' G Z' ε') → AddSubmonoidFormIsHomogeneousData σ.d' G Z ε := fun G => by
    by_cases h : ∃ (Z' : submonoidInProof_2 (σ.r * σ.n)) (ε' : Z'.M → FlipCondition σ.N'), AddSubmonoidFormIsHomogeneousData σ.d' G Z' ε'
    · exact h.imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨@submonoidInProof_2.mk _ Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim,
        fun _ => 0, fun q => (h q).elim⟩
  choose Z ε hZImpl using h1
  have K := fun G => (om _ _ Γ (Z G)).1.some
  choose b hb using fun G => ((om _ _ Γ (Z G)).2 (K G)).2
  have ι := fun r => (hMap_17.topEqAlg (Fin r × Fin r)).some
  have ι' := fun r => (hMap_17.topEqAlg (Fin r)).some
  have h2 : ∀ G, ∃ θ : (J' → addSubmonoidInProof σ.N') →ₗ[ℂ] Matrix (Fin (K G).finrankLeMinpoly) (Fin (K G).finrankLeMinpoly) ℂ, AddSubmonoidFormIsHomogeneousData σ.d' G (Z G) (ε G) →
      ∀ ξ μ, IsHomogeneousEtaleCoordinates σ.d' G ξ (ε G) μ → θ ξ = matrixInProof_100 (b G) ((K G).flipCondition μ) := fun G => by
    by_cases h : AddSubmonoidFormIsHomogeneousData σ.d' G (Z G) (ε G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (polynomialMvPolynomial_3.1 _ _ _ J' G ξ _ _ h).2
    have f := fun ξ μ finiteIndexInProof μ' p q => arrGt _ _ Γ _ (K G) _ _ (hb G) μ μ' ((v ξ).2 μ p).1 ((v finiteIndexInProof).2 μ' q).1
    refine (hMap_17.existsSubringIsIntegralElem (fun ξ μ => IsHomogeneousEtaleCoordinates σ.d' G ξ (ε G) μ) _ (v 0).1
      (fun a ξ μ finiteIndexInProof μ' p q => ⟨_, ((v ξ).2 μ p).2.2 a finiteIndexInProof μ' q, ?_⟩) fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [((f _ _ _ _ p q).1 a).2, map_add, map_smul]
    · exact (f _ _ _ _ p q).2.1 (((v 0).2 μ p).2.1 μ' q)
  choose θ hθ using h2
  have h3 : ∀ G' (P : GenData σ ℂ), ∃ (Ω : (Z G').M → ℂ) (e : Fin σ.r → (Z G').M → FlipCondition σ.N)
      (γ : Fin σ.r → (Z G').M → FlipCondition (σ.r * σ.n)), AddSubmonoidFormIsHomogeneousData σ.d' G' (Z G') (ε G') → ∀ G : J → addSubmonoidInProof σ.N, IsHomogeneousPtsSubringGenData G G' P →
        EtaleCoordinatesEvalCondition_2 G' P (ε G') Ω ∧ ConeEvalCondition_3 G' P (ε G') 1 e ∧ ∀ i, PosSemidefEtaleCoordinatesCondition (e i) (γ i) := fun G' P => by
    by_cases h : AddSubmonoidFormIsHomogeneousData σ.d' G' (Z G') (ε G') ∧ ∃ G : J → addSubmonoidInProof σ.N, IsHomogeneousPtsSubringGenData G G' P
    · obtain ⟨pj, G, hP⟩ := h
      obtain ⟨Ω, mvPowerSeriesPderiv⟩ := (t1 σ J J' G G' P _ _ hP pj).1
      obtain ⟨⟨e, he⟩, hl⟩ := prodEqMul σ J J' G G' P _ _ hP pj 1 (by simp)
      choose γ hγ using fun i => o.hMap_55 _ _ _ (e i) ((hl e he).1 i)
      exact ⟨Ω, e, γ, fun _ _ _ => ⟨mvPowerSeriesPderiv, he, hγ⟩⟩
    · exact ⟨0, 0, 0, fun pj G hP => (h ⟨pj, G, hP⟩).elim⟩
  choose Ω e γ h3 using h3
  choose ϑ hValuePos_4 using fun G' => CardCondition_7.matrixIdentity_5 (θ G') (ι' _)
  refine ⟨⟨m, Γ, Z, ε, K, Ω, e, γ, fun G' => ((√((K G').finrankLeMinpoly : ℝ) : ℝ) : ℂ)⁻¹ • ((ι _).toLinearMap ∘ₗ inlIdentity ∘ₗ θ G'),
    fun G' P => ϑ G' (co (b G') ((K G').top (Ω G' P)))⟩, fun G' h => ⟨hZImpl G' h, ?_, fun G P => h3 G' P (hZImpl G' h) G⟩⟩
  rintro _ rfl
  refine ⟨b G', ι _, ι' _, hb G', fun ξ μ v => ?_, fun P j ξ μ v => (hValuePos_4 G' _ j ξ).trans ?_⟩
  · exact congrArg (fun M => ((√((K G').finrankLeMinpoly : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (inlIdentity M)) (hθ G' (hZImpl G' h) ξ μ v)
  · exact congrArg (fun u => ι' (K G').finrankLeMinpoly (ev u)) (CardCondition_7.idealInclusion (K G') (b G') μ (Ω G' P) fun i => hθ G' (hZImpl G' h) _ _ (v i))

end ProjectiveVarieties.Hodge
