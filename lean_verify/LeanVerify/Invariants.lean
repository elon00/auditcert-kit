import LeanVerify.Transitions
namespace LeanVerify
def auditcert_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= auditcert_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
