import LeanVerify.Security
namespace LeanVerify
theorem auditcert_kit_mint_preserves_cap (st st' : ContractState) (amt val : Nat)
    (hOk : auditcert_kitMint st amt val = some st') :
    st'.totalSupply <= auditcert_kitMaxCap ∧ st'.totalSupply = st.totalSupply + amt := by
  unfold auditcert_kitMint at hOk
  repeat (split at hOk; try contradiction)
  rename_i hL hA hV hCap
  injection hOk with hEq
  subst hEq
  dsimp only
  omega

theorem auditcert_kit_mint_conserves_supply_diff (st st' : ContractState) (amt val : Nat)
    (hInv : st.senderBalance <= st.totalSupply)
    (hOk : auditcert_kitMint st amt val = some st') :
    st'.senderBalance <= st'.totalSupply := by
  unfold auditcert_kitMint at hOk
  repeat (split at hOk; try contradiction)
  injection hOk with hEq
  subst hEq
  dsimp only
  omega
end LeanVerify
