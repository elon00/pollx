import LeanVerify.Transitions
namespace LeanVerify
def pollxSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= pollxMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
