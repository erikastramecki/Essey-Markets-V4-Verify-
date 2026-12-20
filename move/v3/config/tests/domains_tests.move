#[test_only]
module essey_v3_config::domains_tests;

use essey_v3_config::domains;
use std::unit_test::assert_eq;
use sui::address;

fun ascii(bytes: vector<u8>): u256 {
    let mut acc = 0u256;
    let mut i = 0;
    while (i < bytes.length()) {
        acc = (acc << 8) + (bytes[i] as u256);
        i = i + 1;
    };
    acc
}

#[test]
fun max_fee_bps_is_one_thousand() {
    assert_eq!(domains::max_fee_bps(), 1000);
}

#[test]
fun t_dom_1_each_domain_is_its_ascii_tag() {
    assert_eq!(domains::dom_lock(), ascii(b"ess3/lock"));
    assert_eq!(domains::dom_lnull(), ascii(b"ess3/lnull"));
    assert_eq!(domains::dom_resid(), ascii(b"ess3/resid"));
    assert_eq!(domains::dom_rblind(), ascii(b"ess3/rblind"));
    assert_eq!(domains::dom_bid(), ascii(b"ess3/bid"));
    assert_eq!(domains::dom_bounds(), ascii(b"ess3/bounds"));
    assert_eq!(domains::dom_seller(), ascii(b"ess3/seller"));
    assert_eq!(domains::dom_sblind(), ascii(b"ess3/sblind"));
    assert_eq!(domains::dom_item(), ascii(b"ess3/item"));
    assert_eq!(domains::dom_isalt(), ascii(b"ess3/isalt"));
    assert_eq!(domains::dom_inull(), ascii(b"ess3/inull"));
    assert_eq!(domains::dom_dummy(), ascii(b"ess3/dummy"));
    assert_eq!(domains::dom_fee(), ascii(b"ess3/fee"));
    assert_eq!(domains::dom_fblind(), ascii(b"ess3/fblind"));
    assert_eq!(domains::dom_act(), ascii(b"ess3/act"));
    assert_eq!(domains::dom_round(), ascii(b"ess3/round"));
    assert_eq!(domains::dom_offer(), ascii(b"ess3/offer"));
    assert_eq!(domains::dom_req(), ascii(b"ess3/req"));
    assert_eq!(domains::dom_tsalt(), ascii(b"ess3/tsalt"));
    assert_eq!(domains::dom_lblind(), ascii(b"ess3/lblind"));
    assert_eq!(domains::dom_lock_coll(), ascii(b"ess3/lockcoll"));
    assert_eq!(domains::dom_a1(), ascii(b"ess3/a1"));
    assert_eq!(domains::dom_a2(), ascii(b"ess3/a2"));
    assert_eq!(domains::dom_a2o(), ascii(b"ess3/a2o"));
    assert_eq!(domains::dom_a2d(), ascii(b"ess3/a2d"));
    assert_eq!(domains::dom_a3(), ascii(b"ess3/a3"));
    assert_eq!(domains::dom_a6(), ascii(b"ess3/a6"));
    assert_eq!(domains::dom_a6o(), ascii(b"ess3/a6o"));
    assert_eq!(domains::dom_a6d(), ascii(b"ess3/a6d"));
    assert_eq!(domains::dom_a6p(), ascii(b"ess3/a6p"));
    assert_eq!(domains::dom_js(), ascii(b"ess3/js"));
    assert_eq!(domains::dom_jso(), ascii(b"ess3/jso"));
    assert_eq!(domains::dom_dep(), ascii(b"ess3/dep"));
    assert_eq!(domains::dom_blind(), ascii(b"ess3/blind"));
    assert_eq!(domains::dom_health(), ascii(b"ess3/health"));
    assert_eq!(domains::dom_price(), ascii(b"ess3/price"));
    assert_eq!(domains::dom_cl(), ascii(b"ess3/colllock"));
    assert_eq!(domains::dom_kpr(), ascii(b"ess3/kpr"));
    assert_eq!(domains::dom_salekey(), ascii(b"ess3/salekey"));
    assert_eq!(domains::dom_cnull(), ascii(b"ess3/cnull"));
}

#[test]
fun t_dom_1_the_domains_are_distinct_and_inside_the_field() {
    let all = vector[
        domains::dom_lock(),
        domains::dom_lnull(),
        domains::dom_resid(),
        domains::dom_rblind(),
        domains::dom_bid(),
        domains::dom_bounds(),
        domains::dom_seller(),
        domains::dom_sblind(),
        domains::dom_item(),
        domains::dom_isalt(),
        domains::dom_inull(),
        domains::dom_dummy(),
        domains::dom_fee(),
        domains::dom_fblind(),
        domains::dom_act(),
        domains::dom_round(),
        domains::dom_offer(),
        domains::dom_req(),
        domains::dom_tsalt(),
        domains::dom_lblind(),
        domains::dom_lock_coll(),
        domains::dom_a1(),
        domains::dom_a2(),
        domains::dom_a2o(),
        domains::dom_a2d(),
        domains::dom_a3(),
        domains::dom_a6(),
        domains::dom_a6o(),
        domains::dom_a6d(),
        domains::dom_a6p(),
        domains::dom_js(),
        domains::dom_jso(),
        domains::dom_dep(),
        domains::dom_blind(),
        domains::dom_health(),
        domains::dom_price(),
        domains::dom_cl(),
        domains::dom_kpr(),
        domains::dom_salekey(),
        domains::dom_cnull(),
    ];
    let mut i = 0;
    while (i < all.length()) {
        assert!(all[i] < domains::r(), i);
        let mut j = i + 1;
        while (j < all.length()) {
            assert!(all[i] != all[j], i);
            j = j + 1;
        };
        i = i + 1;
    };
    assert_eq!(all.length(), 40);
}

#[test]
fun field_of_reduces_an_id_modulo_r() {
    assert_eq!(domains::field_of(object::id_from_address(@0x1)), 1);
    let over = object::id_from_address(address::from_u256(domains::r() + 5));
    assert_eq!(domains::field_of(over), 5);
    let wrapped = object::id_from_address(address::from_u256(domains::r()));
    assert_eq!(domains::field_of(wrapped), 0);
}

/// Literals shared with `packages/sdk-v3/test/addr-field.test.ts`.
#[test]
fun addr_field_matches_the_sdk_vector() {
    assert_eq!(
        domains::addr_field(@0x0),
        18569430475105882587588266137607568536673111973893317399460219858819262702947,
    );
    assert_eq!(
        domains::addr_field(@0x1),
        14419694244362721544943858897931474467632654955318263294734466139732519292147,
    );
    assert_eq!(
        domains::addr_field(@0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff),
        11125122842284330898544649743259387668776640912112574784570168291860093308854,
    );
    assert_eq!(
        domains::addr_field(@0x1234567890abcdef1234567890abcdef1234567890abcdef1234567890abcdef),
        4216032660216544155321767585597354951815659459802588934559876461964639129376,
    );
    assert_eq!(
        domains::addr_field(address::from_u256(domains::r() + 1)),
        111395766727986682649296047915263229927459198809110488683602241960190719045,
    );
}

#[test]
fun addr_field_of_an_address_above_r_is_inside_the_field() {
    let top = @0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff;
    assert!(top.to_u256() >= domains::r());
    assert!(domains::addr_field(top) < domains::r());
}

#[test]
fun addr_field_separates_an_address_from_its_alias_plus_r() {
    let alias = address::from_u256(domains::r() + 1);
    assert_eq!(domains::field_of(object::id_from_address(alias)), domains::field_of(object::id_from_address(@0x1)));
    assert!(domains::addr_field(alias) != domains::addr_field(@0x1));
}
