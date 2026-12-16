import P.PadicFrobeniusMethod.SenTheory.CompleteSpaceNormOneClass

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.SenOperators.G
open UniformSpace
variable {K A B : Type} [NormedField K] [NormedCommRing A] [NormedAlgebra K A] [NormedCommRing B] [NormedAlgebra K B]

theorem continuousOnGtFderiv_2 {f : A →ₐ[K] B} (h : ∀ x, ‖f x‖ ≤ ‖x‖) : Continuous f :=
  AddMonoidHomClass.continuous_of_bound f 1 fun x => (h x).trans_eq (one_mul _).symm
theorem ext [CompleteSpace B] (f : A →ₐ[K] B) (h : ∀ x, ‖f x‖ ≤ ‖x‖) :
    ∃ f' : Completion A →ₐ[K] B, (∀ x : A, f' x = f x) ∧ ∀ x, ‖f' x‖ ≤ ‖x‖ :=
  have e := Completion.extensionHom_coe f.toRingHom (continuousOnGtFderiv_2 h)
  ⟨⟨Completion.extensionHom f.toRingHom (continuousOnGtFderiv_2 h), fun c => (e _).trans (f.commutes c)⟩, e, fun x => Completion.induction_on x
    (isClosed_le Completion.continuous_extension.norm continuous_norm) fun x =>
      (congrArg _ (e x)).trans_le ((h x).trans_eq (Completion.norm_coe x).symm)⟩

theorem tendstoGtCompletion : AddSubmonoidProjCondition := fun p _ S ζ T => by
  let ι : S.Λ →ₐ[ℚ_[p]] Completion S.Λ := ⟨Completion.coeRingHom, fun _ => rfl⟩
  have n : ∀ x, ‖ι x‖ = ‖x‖ := Completion.norm_coe
  have i : Function.Injective ι := Completion.coe_injective _
  choose b b1Impl b2Impl using fun g => ext (ι.comp (S.a g).toAlgHom) fun x => ((n _).trans (T.iso g x)).le
  replace b1Impl : ∀ g (x : S.Λ), b g x = S.a g x := b1Impl
  have m1 : ∀ x, b 1 x = x := congrFun (Completion.ext (continuousOnGtFderiv_2 (b2Impl 1)) continuous_id fun x => by rw [b1Impl, map_one]; rfl)
  have m : ∀ g h x, b (g * h) x = b g (b h x) := fun g h => congrFun (Completion.ext (continuousOnGtFderiv_2 (b2Impl _)) ((continuousOnGtFderiv_2 (b2Impl g)).comp (continuousOnGtFderiv_2 (b2Impl h)))
    fun x => by rw [b1Impl, b1Impl, b1Impl, map_mul]; rfl)
  have : IsUltrametricDist (Completion S.Λ) := .isUltrametricDist_of_forall_norm_add_le_max_norm fun x y =>
    Completion.induction_on₂ x y (isClosed_le (by fun_prop) (by fun_prop)) fun x y => by
      simpa only [← Completion.coe_add, Completion.norm_coe] using IsUltrametricDist.norm_add_le_max x y
  have : NormOneClass (Completion S.Λ) := ⟨(n 1).trans norm_one⟩
  obtain ⟨a, e, l⟩ : ∃ a : S.G →* Completion S.Λ ≃ₐ[ℚ_[p]] Completion S.Λ, (∀ g x, a g (ι x) = ι (S.a g x)) ∧ ∀ g x, ‖a g x‖ = ‖x‖ :=
    ⟨.mk' (fun g => .ofAlgHom (b g) (b g⁻¹) (AlgHom.ext fun x => (m _ _ x).symm.trans (by rw [mul_inv_cancel, m1]; rfl))
      (AlgHom.ext fun x => (m _ _ x).symm.trans (by rw [inv_mul_cancel, m1]; rfl))) fun g h => AlgEquiv.ext (m g h), b1Impl,
        fun g x => (b2Impl g x).antisymm ((b2Impl g⁻¹ (b g x)).trans_eq' (by rw [← m, inv_mul_cancel, m1]))⟩
  have fx : ∀ {N x}, S.subgroupRingAut N x → ∀ g ∈ N, a g (ι x) = ι x := fun h g u => (e g _).trans (congrArg ι (h g u))
  refine ⟨⟨Completion S.Λ, S.G, a, S.χ, S.𝒪⟩, ι, .refl _, inferInstanceAs (CompleteSpace (Completion S.Λ)), ⟨T.odd, l, T.inlEqMvPolynomial, T.aevalIdentity_3,
    ⟨Completion.denseRange_coe, ?_⟩, fun N u => ?_, ⟨(congrArg ι T.rtImpl.1).trans (map_one ι), by simpa using! congrArg ι T.rtImpl.2.1, fun j =>
      ⟨(map_pow ι _ p).symm.trans (congrArg ι (T.rtImpl.2.2 j).1), (n _).trans_le (T.rtImpl.2.2 j).2.1, fun g => (e g _).trans
        ((congrArg ι ((T.rtImpl.2.2 j).2.2 g)).trans (map_pow ι _ _))⟩⟩, ?_⟩, n, fun g => ⟨rfl, e g⟩,
    fun N => (congrArg (· ∈ S.𝒪) N.map_id.symm).to_iff, fun S₀ f _ h => (ext f h).imp fun f' k => ⟨AlgHom.ext k.1, k.2⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨fun g => ⟨_, (e g x).symm⟩, (T.smImpl.2 x trivial).2.imp fun N h => ⟨h.1, fx h.2⟩⟩
  · obtain ⟨k, x, y, α, h1, h2, h3⟩ := T.bas N u
    replace h1 := fun w h => And.intro (ι.mem_range_self w) (And.intro (fx (h1 w h).2.1) ((n w).trans_le (h1 w h).2.2))
    refine ⟨k, ι ∘ x, ι ∘ y, ι α, ?_, fun h u => ?_, (finsum_congr fun c => e _ α).trans
      ((ι.toRingHom.toAddMonoidHom.map_finsum_of_injective i fun c : S.χ.ker ⧸ N.subgroupOf S.χ.ker => S.a c.out.1 α).symm.trans ((congrArg ι h3).trans (map_one ι)))⟩
    · rintro _ (rfl | ⟨j, rfl | rfl⟩)
      exacts [h1 _ (.inl rfl), h1 _ (.inr ⟨j, .inl rfl⟩), h1 _ (.inr ⟨j, .inr rfl⟩)]
    simpa only [map_sum, map_mul, ← e, apply_ite ι, map_one, map_zero] using! congrArg ι (h2 h u)
  rintro _ ⟨x, rfl⟩ h k
  refine AddSubgroup.closure_mono ?_ ((ι.toRingHom.toAddMonoidHom.map_closure _).le ⟨x, T.cyc x trivial (fun g u => i ((e g x).symm.trans (h g u)))
    ((n x).ge.trans k), rfl⟩)
  rintro _ ⟨_, ⟨c, -, j, r, u, v, rfl⟩, rfl⟩
  exact ⟨ι c, ⟨c, rfl⟩, j, r, fx u, (n c).trans_le v, (map_mul ι _ _).trans (congrArg _ (map_pow ι _ _))⟩

end PureShimura.SenOperators.G
