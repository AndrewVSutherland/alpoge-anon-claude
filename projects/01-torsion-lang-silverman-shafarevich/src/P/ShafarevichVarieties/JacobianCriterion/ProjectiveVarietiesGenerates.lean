import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3
set_option autoImplicit false

open MvPolynomial ProjectiveVarieties SmoothHypersurfaces

theorem ProjectiveVarieties.projectiveVarietiesGenerates : ProjectiveVarieties.IdealInrBoundCondition → ProjectiveVarieties.SubringGenCondition → ProjectiveVarieties.GeneratesInProof → ProjectiveVarieties.CharZeroIdealCondition_8 := by
  intro hSB branchInProof_26 logSc N n d a b K J _ _ _ I G hM hlocNoeth hG
  obtain ⟨h1, h2, -, -, h5, h6Impl, -⟩ := hSB N K (ProjectiveVarieties.gen G)
  obtain ⟨hptImpl, -, -, -⟩ := branchInProof_26 N K J G
  have hgen : ProjectiveVarieties.gen G = Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} := by
    show Ideal.span (Set.range G) = _
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 fun g hg => ?_)
    · rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ((hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩))
    · exact (Submodule.span_le (p := (Ideal.span (Set.range G)).restrictScalars K)).2
        (fun x hx => Ideal.subset_span hx) ((hG g).2 hg)
  have hsatImpl : ProjectiveVarieties.inrBound (ProjectiveVarieties.gen G) = I := by
    ext f
    rw [hM.cut f, ← hgen]
    exact Iff.rfl
  obtain ⟨P, hPp, hIntegralRingHom, hIntegralRingHom_2⟩ := hM.integral K (RingHom.id K)
  have hmapid : I.map (MvPolynomial.map (RingHom.id K)) = I := by
    rw [show (MvPolynomial.map (RingHom.id K) : ProjectiveVarieties.AddSubmonoidSubmoduleCarrier N K →+* ProjectiveVarieties.AddSubmonoidSubmoduleCarrier N K) = RingHom.id _ from
      RingHom.ext MvPolynomial.map_id, Ideal.map_id]
  have hProjectiveVarietiesIdentity_4 : ProjectiveVarieties.inrBound I = I := by rw [← hsatImpl]; exact h2
  have hIP : ∀ f ∈ I, f ∈ P := fun f hf => (hIntegralRingHom f).2 (by rw [hmapid]; exact fun _ => ⟨0, by simpa using hf⟩)
  have qParamInProof_5 : ∀ f ∈ P, f ∈ I := fun f hf => by
    have h := (hIntegralRingHom f).1 hf
    rw [hmapid] at h
    rw [← hProjectiveVarietiesIdentity_4]
    exact h
  have polynomialInProof_119 : ∀ l, (X l : ProjectiveVarieties.AddSubmonoidSubmoduleCarrier N K) ∉ P := fun l h =>
    MvPolynomial.X_ne_zero l (hIntegralRingHom_2 _ h (MvPolynomial.isHomogeneous_X (R := K) l))
  obtain ⟨e, γ, hc⟩ := hM.canonical
  have rangeConst : ProjectiveVarieties.IsHomogeneousEvalCondition n a b e (ProjectiveVarieties.gen G) γ := (h6Impl n a b e γ).1 (by rw [hsatImpl]; exact hc)
  have hfr : ∀ (k : Type) [Field k] (φ : K →+* k) (x : Fin N → k), ProjectiveVarieties.subringInProof_3 (ProjectiveVarieties.gen G) φ x →
      ∃ w : Fin (n + 1) → Fin N → k, ProjectiveVarieties.OrthonormalCondition (ProjectiveVarieties.gen G) φ x w := by
    intro k _ φ x hx
    obtain ⟨w, -, hw, hs, -⟩ := rangeConst.2 k φ x hx.1 hx.2
    exact ⟨w, hw, hs⟩
  have hsmImpl : ProjectiveVarieties.SubringGenCondition_2 (N - (n + 1)) G := by
    refine logSc N (N - (n + 1)) K J G (fun k _ φ x hx => ?_) (fun ι κ => ?_)
    · obtain ⟨w, hw⟩ := hfr k φ x hx
      exact (((hptImpl k φ x).2 hx).2 n w hw).2.1
    · intro l
      obtain ⟨f, hf⟩ := h5 (adjugateEqPerm G ι κ) (fun k _ φ x hx => by
        obtain ⟨w, hw⟩ := hfr k φ x hx
        exact (((hptImpl k φ x).2 hx).2 n w hw).2.2 ι κ) l
      have hfI : (X l * adjugateEqPerm G ι κ) ^ f ∈ I := by rw [← hsatImpl]; exact h1 hf
      have hm : adjugateEqPerm G ι κ ∈ P :=
        (hPp.mem_or_mem (hPp.mem_of_pow_mem f (hIP _ hfI))).resolve_left (polynomialInProof_119 l)
      have hmI : adjugateEqPerm G ι κ ∈ ProjectiveVarieties.inrBound (ProjectiveVarieties.gen G) := by rw [hsatImpl]; exact qParamInProof_5 _ hm
      exact hmI l
  have hspImpl : ProjectiveVarieties.IndexMatrixCondition (ProjectiveVarieties.gen G) := by
    intro k _ _ φ l hl
    obtain ⟨Q, hQp, hIntegral_4, hIntegral_5⟩ := hM.integral k φ
    have isCoprimeIdeal_4 : ∀ p ∈ I.map (MvPolynomial.map φ), p ∈ Q := fun p hp =>
      (hIntegral_4 p).2 fun _ => ⟨0, by simpa using hp⟩
    have hradImpl : (∑ i, C (l i) * X i : ProjectiveVarieties.AddSubmonoidSubmoduleCarrier N k) ∈ (I.map (MvPolynomial.map φ)).radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k), MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      by_cases h0 : x = 0
      · subst h0
        simp
      · have hon : ProjectiveVarieties.subringInProof_3 (ProjectiveVarieties.gen G) φ x := ⟨h0, fun f hf => by
          have hfI : f ∈ I := by rw [← hsatImpl]; exact h1 hf
          have := MvPolynomial.mem_zeroLocus_iff.1 hx _ (Ideal.mem_map_of_mem (MvPolynomial.map φ) hfI)
          simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] using this⟩
        have := hl x hon
        simpa [MvPolynomial.aeval_def, map_sum] using this
    obtain ⟨m, hm⟩ := hradImpl
    have hL0Impl : (∑ i, C (l i) * X i : ProjectiveVarieties.AddSubmonoidSubmoduleCarrier N k) = 0 := hIntegral_5 _ (hQp.mem_of_pow_mem m (isCoprimeIdeal_4 _ hm))
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => (MvPolynomial.isHomogeneous_X (R := k) i).C_mul (l i))
    funext i
    have := congrArg (MvPolynomial.eval (Pi.single i (1 : k))) hL0Impl
    simpa [Pi.single_apply] using this
  refine ⟨?_, hsatImpl⟩
  unfold ProjectiveVarieties.GenInrBoundCondition ProjectiveVarieties.IsHomogeneousGenCondition
  refine ⟨⟨fun j => ((hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)).2, hsmImpl, e, γ, rangeConst⟩, hspImpl,
    by rw [hsatImpl]; exact hlocNoeth, fun f hf hd => (hG f).2 ⟨by rw [← hsatImpl]; exact hf, hd⟩⟩
