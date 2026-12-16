import P.IntegralShimuraModels.IntegralAffineCharts.UY

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.B2Impl
open Matrix PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData
open IntegralLieConnections (RangeIsAlgClosedCondition matrixSubmoduleZMod subsemiringDep addSubgroupLam subfieldInProof_2 continuousInProof_2 matrixMembership constantCoeffEqAdd ClosureIsPreconnectedCondition)
section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {N n : ℕ} (ψ : B →+* B')
theorem sumIdentity_106 {ι : Type} [Fintype ι] (x : ι → B) (c : ι → FlipCondition N B) : (∑ i, x i • c i).map ψ = ∑ i, ψ (x i) • (c i).map ψ := by
  ext a b; simp [Matrix.sum_apply]
theorem algebraMapIdentity_2 (L : LieLattice N) (x : MatrixMvPolynomialCondition N B) : (ad L B x).map ψ = ad L B' (ψ ∘ x) := by
  ext a b; simp [ad, Matrix.sum_apply]
theorem mapMatrixIdentity (g : FlipCondition N B) (x : MatrixMvPolynomialCondition N B) : ψ ∘ (g *ᵥ x) = g.map ψ *ᵥ (ψ ∘ x) := funext fun i => ψ.map_mulVec g x i
theorem sumIdentity_460 {ι : Type} [Fintype ι] (c : Fin N → FlipCondition N B) (z : ι → B) (x : ι → MatrixMvPolynomialCondition N B) :
    continuousInProof_2 c (∑ j, z j • x j) = ∑ j, z j • continuousInProof_2 c (x j) := by
  simp only [continuousInProof_2, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, Finset.smul_sum, smul_assoc]
  exact Finset.sum_comm
theorem mulIdentity_161 {c c' : Fin N → FlipCondition N B} {g : FlipCondition N B} (h : ∀ x, g * continuousInProof_2 c x = continuousInProof_2 c' (g *ᵥ x) * g) (x : MatrixMvPolynomialCondition N B') :
    g.map ψ * continuousInProof_2 (fun i => (c i).map ψ) x = continuousInProof_2 (fun i => (c' i).map ψ) (g.map ψ *ᵥ x) * g.map ψ := by
  rw [show x = ∑ j, x j • ψ ∘ Pi.single j 1 by ext i; simp [Pi.single_apply, apply_ite ψ], mulVec_sum]
  simp only [mulVec_smul, sumIdentity_460, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← mapMatrixIdentity]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have := congrArg (·.map ψ) (h (Pi.single j 1))
  simp only [Matrix.map_mul, continuousInProof_2, sumIdentity_106] at this
  exact this
theorem toLinearMapToAddMonoidHom (d : Derivation ℤ B' B') : FrameCondition ψ (d.toLinearMap.toAddMonoidHom.comp ψ.toAddMonoidHom) := fun a b =>
  (congrArg d (map_mul ψ a b)).trans ((d.leibniz _ _).trans (congrArg _ (mul_comm _ _)))
theorem aevalEqZero_6 [IsDomain B] [CharZero B] (d : Derivation ℤ B B) {r : B} (h : IsAlgebraic ℤ r) : d r = 0 := by
  obtain ⟨f, z, e⟩ := h
  induction k : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ m ih =>
  have o : f.natDegree ≠ 0 := fun o => z (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero o] at e ⊢
    rw [show f.coeff 0 = 0 by simpa using e, map_zero])
  have := d.comp_aeval_eq r f
  rw [e, map_zero, smul_eq_mul, zero_eq_mul] at this
  exact this.elim (fun w => ih _ (k ▸ Polynomial.natDegree_derivative_lt o) _
    (mt Polynomial.natDegree_eq_zero_of_derivative_eq_zero o) w rfl) id
variable {s : DepTauCardDepData} {P : RangeIsAlgClosedCondition A s.N n} {φ : A →+* B} {g : FlipCondition s.N B}
include ψ in
theorem subfieldInProof_18 (h : subfieldInProof_2 s B) : subfieldInProof_2 s B' := ⟨map_ofNat ψ 2 ▸ h.1.map ψ, by
  rw [show isKillingDistinct s.L B' = ψ.mapMatrix (isKillingDistinct s.L B) from Matrix.ext fun _ _ => (map_intCast ψ _).symm, ← RingHom.map_det]
  exact h.2.map ψ⟩
theorem mapMatrixMulIdentity (h : matrixSubmoduleZMod P φ g) : matrixSubmoduleZMod P (ψ.comp φ) (g.map ψ) := by
  refine ⟨h.1.map ψ.mapMatrix, fun x => (mulIdentity_161 ψ h.2.1 x).trans (congrArg (fun c => continuousInProof_2 c _ * _) (funext fun i =>
    Matrix.ext fun _ _ => map_intCast ψ _)), ?_⟩
  have := congrArg (·.map ψ) h.2.2
  simp only [Matrix.map_mul, RangeIsAlgClosedCondition.ad, continuousInProof_2, sumIdentity_106, matrixMembership, diagonal_map (map_zero ψ), map_sub, map_natCast, map_one] at this
  exact this
theorem existsSubsemiringDepUnits {𝒬} (h : subsemiringDep P 𝒬 φ g) : subsemiringDep P 𝒬 (ψ.comp φ) (g.map ψ) := ⟨mapMatrixMulIdentity ψ h.1, fun Q m => by
  rw [← MvPolynomial.map_map, ← h.2 Q m, constantCoeffEqAdd, constantCoeffEqAdd, MvPolynomial.eval₂_comp_left]
  exact congrArg₂ (MvPolynomial.eval₂ · · Q) (RingHom.ext_int _ _) (funext fun i => by simp [mulVec, dotProduct])⟩
theorem renameEqCoeff (de : SubmoduleAnalyticOnNhdCondition) (e : SubmoduleSubalgebraMonoConditionData P.t) (o : P.SubringLamCondition) (d : Derivation ℤ B B) : P.affineHeightIdeal φ d :=
  ((de _ _ _ e).2 P.d fun i j => (o.dt i j).1).2 _ φ _ (toLinearMapToAddMonoidHom φ d)
end
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {W : DetIdentityAlgAlgebraicNumbersToData D C s K} {l N p M : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l} {v : valuationSubringInProof p} {R : Type} [CommRing R]
  (δ : W.CardSubMembershipCondition v M R)
structure BsImpl (d : Fin s.m → Derivation ℤ R R) (a : Fin s.m → MatrixMvPolynomialCondition s.N R) : Prop where
  du : AddSubgroupCondition d (δ.φ ∘ (W.P δ.j).t) ∧ ∀ i j r, d i (d j r) = d j (d i r)
  ch : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e, FrameCondition ψ e → (∀ r, e r = ∑ j, e (δ.φ ((W.P δ.j).t j)) * ψ (d j r)) ∧
    δ.g.map e + δ.g.map ψ * ∑ j, e (δ.φ ((W.P δ.j).t j)) • ((W.P δ.j).Γ j).map (ψ.comp δ.φ) =
      ad s.L B (∑ j, e (δ.φ ((W.P δ.j).t j)) • ψ ∘ a j) * δ.g.map ψ
  cn : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e b, addSubgroupLam (W.P δ.j) (ψ.comp δ.φ) (δ.g.map ψ) e b ↔
    b = ∑ j, e (ψ (δ.φ ((W.P δ.j).t j))) • ψ ∘ a j
theorem algebraMapIdentity (de : SubmoduleAnalyticOnNhdCondition) (co : ClosureIsPreconnectedCondition) (A : W.FinFiniteDimensionalAlgebraicData H N) : ∃ d a, BsImpl δ d a := by
  obtain ⟨e, o, u, -⟩ := A.etaleLam δ.j
  obtain ⟨⟨d, h⟩, k⟩ := de _ _ _ δ.grImpl.1
  choose a ha _ using fun j => (co s _ _ _ δ.φ o (subfieldInProof_18 δ.φ u) _ δ.iso.1).1 (d j) (renameEqCoeff de e o (d j))
  have ch : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e, FrameCondition ψ e → δ.g.map e + δ.g.map ψ * ∑ j, e (δ.φ ((W.P δ.j).t j)) •
      ((W.P δ.j).Γ j).map (ψ.comp δ.φ) = ad s.L B (∑ j, e (δ.φ ((W.P δ.j).t j)) • ψ ∘ a j) * δ.g.map ψ := fun ψ e b => by
    rw [show δ.g.map e = ∑ j, e (δ.φ ((W.P δ.j).t j)) • (δ.g.map (d j)).map ψ from Matrix.ext fun x y =>
      ((Matrix.sum_apply _ _ _ _).trans ((k d h).2 _ ψ e b _).symm).symm]
    refine Eq.trans ?_ (congrArg (· * δ.g.map ψ) (sumIdentity_460 (fun i => (s.L.c i).map Int.cast) _ fun j => ψ ∘ a j).symm)
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (·.map ψ) (ha j).2
    simp only [RangeIsAlgClosedCondition.isIntegralToSubring, show ∀ i, d j (δ.φ _) = _ from h j, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Matrix.map_mul, Matrix.map_add _ (map_add ψ), algebraMapIdentity_2] at this
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    exact congrArg _ this
  exact ⟨d, a, ⟨h, (k d h).1⟩, fun ψ e b => ⟨(k d h).2 _ ψ e b, ch ψ e b⟩, fun ψ e' b =>
    have c : addSubgroupLam (W.P δ.j) (ψ.comp δ.φ) (δ.g.map ψ) e' (∑ j, e' (ψ (δ.φ ((W.P δ.j).t j))) • ψ ∘ a j) := ⟨renameEqCoeff de e o e', ch ψ _ (toLinearMapToAddMonoidHom ψ e')⟩
    ⟨fun w => ((co s _ _ _ (ψ.comp δ.φ) o (subfieldInProof_18 (ψ.comp δ.φ) u) _ (mapMatrixMulIdentity ψ δ.iso.1)).1 e' c.1).unique w c, fun w => w ▸ c⟩⟩
variable {δ} {d : Fin s.m → Derivation ℤ R R} {a₀ : Fin s.m → MatrixMvPolynomialCondition s.N R}
theorem BsImpl.hasImpl [Fact p.Prime] (b : BsImpl δ d a₀) {a : EtaleCoordinates v C s M} {ι : R →+* a.R} (h : SrcCompatAevalIffTgtData a δ ι) (i : Fin s.m) :
    a.A i = ι ∘ a₀ i ∧ ∀ r, a.d i (ι r) = ι (d i r) := by
  have e : ∀ j, a.d i (ι (δ.φ ((W.P δ.j).t j))) = if i = j then 1 else 0 := fun j => (h.t j).1 ▸ a.dt i j
  exact ⟨((b.cn ι _ _).1 (h.t i).2).trans (by simp only [e]; simp), fun r => ((b.ch ι _ (toLinearMapToAddMonoidHom ι (a.d i))).1 r).trans
    ((Finset.sum_congr rfl fun j _ => congrArg (· * _) (e j)).trans (by simp))⟩
theorem CardSubMembershipCondition.etaleLam (ez : IsNoetherianRingFiniteTypeCondition) (A : W.FinFiniteDimensionalAlgebraicData H N) (δ : W.CardSubMembershipCondition v M R) : δ.φ.Etale ∧ δ.lam.Etale ∧
    SubmoduleSubalgebraMonoConditionData (Subring.inclusion δ.mulMemToSubmodule.le ∘ (W.P δ.j).t) :=
  have k := (ez _ _ _ (A.etaleLam δ.j).1).2.2.2.1
  have e := (k _ _).1.2 δ.mulMemToSubmodule.etaleLam
  ⟨(k _ _).1.1 δ.grImpl.1, ((ez _ _ _ e).2.2.2.1 _ _).1.1 δ.grImpl.1, e⟩

end PureShimura.IntegralAffineCharts.B2Impl
