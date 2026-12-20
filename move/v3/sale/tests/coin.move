/// A `Coin` that is not `sui::coin`'s: the same module and struct name under this package's address.
#[test_only]
module essey_v3_sale::coin;

public struct Coin<phantom T> has key, store { id: UID }

public fun new<T>(ctx: &mut TxContext): Coin<T> { Coin { id: object::new(ctx) } }
